"""Aplicación WSGI de gestión deportiva para Render con disco persistente."""
import os
import hashlib
import hmac
import json
import re
import secrets
from http import HTTPStatus
import sqlite3
import threading
import time
from wsgiref.util import FileWrapper
from collections import deque
from contextlib import closing
from http.cookies import CookieError, SimpleCookie
from pathlib import Path

ROOT = Path(__file__).resolve().parent
COOKIE = "torneo_sesion"
PASSWORD_ROUNDS = 600_000
STATE_LIMIT = 251 * 1024 * 1024
SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY, username TEXT NOT NULL, lookup TEXT NOT NULL UNIQUE,
    role TEXT NOT NULL CHECK(role IN ('admin','consulta')),
    salt BLOB NOT NULL, password_hash BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS sessions (
    token BLOB PRIMARY KEY, user_id INTEGER NOT NULL REFERENCES users(id),
    expires INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS tournament (
    id INTEGER PRIMARY KEY CHECK(id=1), revision INTEGER NOT NULL DEFAULT 0,
    current_state TEXT, previous_state TEXT
);
INSERT OR IGNORE INTO tournament(id) VALUES(1);
"""


class RequestError(Exception):
    def __init__(self, status, message):
        self.status = status
        self.message = message


def database(path):
    db = sqlite3.connect(path, timeout=15)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA foreign_keys=ON")
    return db


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def digest(token):
    return hashlib.sha256(token.encode()).digest()


def password_hash(password, salt):
    return hashlib.pbkdf2_hmac("sha256", password.encode(), salt, PASSWORD_ROUNDS)


def credentials(data):
    name, password = data.get("username"), data.get("password")
    name = name.strip() if isinstance(name, str) else ""
    if not re.fullmatch(r"[\w.\-]{3,64}", name):
        raise RequestError(400, "Usa de 3 a 64 letras, números, puntos, guiones o guiones bajos para el usuario.")
    if not isinstance(password, str) or not 10 <= len(password) <= 128:
        raise RequestError(400, "La contraseña debe tener entre 10 y 128 caracteres.")
    return name, password


def public_user(row):
    return {"username": row["username"], "role": row["role"]}


def fields(record, names):
    # Ningún campo público puede utilizarse para transferir un objeto completo.
    return {key: record[key] if type(record.get(key)) in (str, int, float) else "" for key in names.split()}


def records(obj, key):
    value = obj.get(key)
    return [item for item in value if isinstance(item, dict)] if isinstance(value, list) else []


def public_state(state):
    tournaments = []
    for obj in records(state, "tournaments"):
        result = fields(obj, "id name season league")
        result["teams"] = [fields(team, "id name category groupId") for team in records(obj, "teams")]
        result["groups"] = [fields(group, "id name") for group in records(obj, "groups")]
        rules = obj.get("rules", {})
        if not isinstance(rules, dict):
            rules = {}
        result["rules"] = {key: rules.get(key, default) if type(rules.get(key, default)) is int else default
                           for key, default in (("win", 3), ("draw", 1), ("loss", 0), ("woWinner", 3), ("woLoser", 0))}
        tiebreak = rules.get("tiebreak")
        result["rules"]["tiebreak"] = [v for v in tiebreak if v in ("pts", "gd", "gf", "pg", "h2h")] if isinstance(tiebreak, list) else ["pts", "gd", "gf", "h2h"]
        venues = {str(venue.get("id")): fields(venue, "name")["name"] for venue in records(obj, "venues")}
        matches = []
        for key in ("matches", "knockoutMatches"):
            for match in records(obj, key):
                view = fields(match, "id homeId awayId date time scoreHome scoreAway status round category stage groupId tieHome tieAway woTeamId")
                view["venue"] = venues.get(str(match.get("venueId")), "")
                if key == "knockoutMatches":
                    view["status"] = "jugado" if view["scoreHome"] != "" and view["scoreAway"] != "" else "programado"
                else:
                    view["stage"] = ""
                matches.append(view)
        result["matches"] = matches
        tournaments.append(result)
    return {"tournaments": tournaments}


class Application:
    def __init__(self, db_path, hostname):
        self.db_path = db_path
        self.hostname = hostname
        self.attempts = {}
        self.lock = threading.Lock()

    def __call__(self, environ, start_response):
        request = Request(self, environ)
        request.dispatch()
        start_response(request.status, request.response_headers)
        return request.output

    def check_rate(self, operation, name):
        # Dos límites por minuto cubren intentos
        # repetidos sobre una cuenta y nombres de usuario rotativos.
        now = time.monotonic()
        with self.lock:
            self.attempts = {k: v for k, v in self.attempts.items() if v and now - v[-1] < 60}
            for key, maximum in (((operation, "*"), 90), ((operation, name.casefold()), 12)):
                attempts = self.attempts.setdefault(key, deque())
                while attempts and now - attempts[0] >= 60:
                    attempts.popleft()
                if len(attempts) >= maximum:
                    raise RequestError(429, "Demasiados intentos. Vuelve a probar en un minuto.")
                attempts.append(now)


class Request:
    def __init__(self, server, environ):
        self.server = server
        self.environ = environ
        self.command = environ["REQUEST_METHOD"]
        self.rfile = environ["wsgi.input"]
        self.output = []
        self.headers = {key[5:].replace("_", "-").lower(): value
                        for key, value in environ.items() if key.startswith("HTTP_")}

    def response(self, status, mime="application/json; charset=utf-8", size=0, **extra):
        self.status = f"{status} {HTTPStatus(status).phrase}"
        self.response_headers = [
            ("Content-Type", mime), ("Content-Length", str(size)),
            ("Cache-Control", "no-store"), ("X-Content-Type-Options", "nosniff"),
            ("Referrer-Policy", "same-origin"), ("X-Frame-Options", "DENY"),
            *extra.items(),
        ]

    def answer(self, value, status=200, headers=None):
        content = encode(value).encode()
        self.response(status, size=len(content), **(headers or {}))
        self.output = [content]

    def snapshot(self, stored, metadata=""):
        # La fila ya contiene JSON validado. Evita reconstruir en memoria un
        # campeonato completo con las fotos de sus jugadores para devolverlo.
        content = (stored or "null").encode("utf-8")
        prefix = b'{"state":'
        suffix = (metadata + "}").encode("ascii")
        self.response(200, size=len(prefix) + len(content) + len(suffix))
        self.output = [prefix, content, suffix]

    def body(self, maximum):
        if self.environ.get("CONTENT_TYPE", "").split(";")[0].strip() != "application/json":
            raise RequestError(415, "Se requiere una solicitud JSON.")
        length = self.environ.get("CONTENT_LENGTH", "")
        if not length.isdecimal():
            raise RequestError(411, "Falta el tamaño de la solicitud.")
        length = int(length)
        if not 1 <= length <= maximum:
            raise RequestError(413, "El contenido enviado está vacío o excede el límite.")
        try:
            value = json.loads(self.rfile.read(length).decode("utf-8"))
        except (ValueError, RecursionError):
            raise RequestError(400, "El contenido JSON es inválido.")
        if not isinstance(value, dict):
            raise RequestError(400, "Se esperaba un objeto JSON.")
        return value

    def session_key(self):
        try:
            jar = SimpleCookie()
            jar.load(self.headers.get("cookie", ""))
            cookie = jar.get(COOKIE)
            return digest(cookie.value) if cookie and re.fullmatch(r"[A-Za-z0-9_-]{43}", cookie.value) else b""
        except CookieError:
            return b""

    def user(self, db):
        return db.execute("""SELECT u.id, u.username, u.role FROM users AS u
            JOIN sessions AS s ON s.user_id=u.id WHERE s.token=? AND s.expires>?""",
                          (self.session_key(), int(time.time()))).fetchone()

    def require(self, user, admin=False):
        if not user:
            raise RequestError(401, "Inicia sesión para continuar.")
        if admin and user["role"] != "admin":
            raise RequestError(403, "Se necesita una cuenta administradora.")

    def start_session(self, db, user_id, remember):
        token = secrets.token_urlsafe(32)
        now = int(time.time())
        duration = (30 * 24 if remember else 12) * 3600
        db.execute("DELETE FROM sessions WHERE expires<=? OR token=?", (now, self.session_key()))
        db.execute("INSERT INTO sessions VALUES(?,?,?)", (digest(token), user_id, now + duration))
        return {"Set-Cookie": f"{COOKIE}={token}; Path=/; HttpOnly; Secure; SameSite=Strict" +
                (f"; Max-Age={duration}" if remember else "")}

    def dispatch(self):
        try:
            path = self.environ.get("PATH_INFO", "")
            if self.command == "GET" and path == "/salud":
                self.answer({"ok": True})
                return
            host = self.headers.get("host", "").lower()
            if host != self.server.hostname:
                raise RequestError(403, "Dirección del sitio no válida.")
            if self.command != "GET":
                origin = self.headers.get("origin")
                if (origin is not None and origin != "https://" + host) or self.headers.get("sec-fetch-site") == "cross-site":
                    raise RequestError(403, "Origen no permitido.")
            with closing(database(self.server.db_path)) as db:
                self.route(db, path)
        except RequestError as err:
            self.answer({"error": err.message}, err.status)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except (sqlite3.Error, OSError) as err:
            print("Error de almacenamiento:", type(err).__name__, flush=True)
            self.answer({"error": "No se pudo acceder al almacenamiento del torneo."}, 503)
        except (ValueError, OverflowError, RecursionError):
            self.answer({"error": "Los datos tienen un formato no válido."}, 400)

    def route(self, db, path):
        user = self.user(db)
        if self.command == "GET" and path in ("/", "/app", "/consulta"):
            if path != "/" and not user:
                self.response(303, Location="/")
                return
            if path == "/app" and user["role"] != "admin":
                self.response(303, Location="/consulta")
                return
            file = ROOT / {"/": "acceso.html", "/app": "index.html", "/consulta": "consulta.html"}[path]
            self.response(200, "text/html; charset=utf-8", file.stat().st_size)
            self.output = self.environ.get("wsgi.file_wrapper", FileWrapper)(file.open("rb"), 65536)
            return
        if path == "/api/session" and self.command == "GET":
            self.answer({"setup": False, "user": public_user(user) if user else None})
        elif path == "/api/logout" and self.command == "POST":
            with db:
                db.execute("DELETE FROM sessions WHERE token=?", (self.session_key(),))
            self.answer({"ok": True}, headers={"Set-Cookie": f"{COOKIE}=; Path=/; Max-Age=0; HttpOnly; Secure; SameSite=Strict"})
        elif path in ("/api/register", "/api/login", "/api/users") and self.command == "POST":
            self.auth(db, path, user)
        elif path == "/api/users" and self.command == "GET":
            self.require(user, admin=True)
            users = db.execute("SELECT username,role FROM users ORDER BY lookup")
            self.answer({"users": [dict(u) for u in users]})
        elif path == "/api/state" and self.command == "PUT":
            self.require(user, admin=True)
            self.save_state(db)
        elif path in ("/api/state", "/api/previous", "/api/consulta") and self.command == "GET":
            self.require(user, admin=path != "/api/consulta")
            if path == "/api/previous":
                row = db.execute("SELECT previous_state FROM tournament WHERE id=1").fetchone()
                self.snapshot(row[0])
            else:
                row = db.execute("SELECT current_state,revision,previous_state IS NOT NULL FROM tournament WHERE id=1").fetchone()
                if path == "/api/consulta":
                    self.answer(public_state(json.loads(row[0]) if row[0] else {}))
                else:
                    self.snapshot(row[0], f',"revision":{row[1]},"hasPrevious":{encode(bool(row[2]))}')
        else:
            raise RequestError(404, "Ruta no disponible.")

    def auth(self, db, path, user):
        if path == "/api/users":
            self.require(user, admin=True)
        data = self.body(8192)
        name, password = credentials(data)
        self.server.check_rate(path, name)
        if path == "/api/login":
            row = db.execute("SELECT * FROM users WHERE lookup=?", (name.casefold(),)).fetchone()
            computed = password_hash(password, row["salt"] if row else bytes(16))
            if not row or not hmac.compare_digest(computed, row["password_hash"]):
                raise RequestError(401, "Usuario o contraseña incorrectos.")
            with db:
                headers = self.start_session(db, row["id"], data.get("remember") is True)
            self.answer({"user": public_user(row)}, headers=headers)
            return
        role = "consulta"
        if path == "/api/users":
            role = data.get("role")
            if role not in ("admin", "consulta"):
                raise RequestError(400, "Elige un rol válido.")
        salt = secrets.token_bytes(16)
        hashed = password_hash(password, salt)
        with db:
            db.execute("BEGIN IMMEDIATE")
            try:
                row = db.execute("INSERT INTO users(username,lookup,role,salt,password_hash) VALUES(?,?,?,?,?)",
                                 (name, name.casefold(), role, salt, hashed))
            except sqlite3.IntegrityError:
                raise RequestError(409, "Ese nombre de usuario ya está registrado.")
            headers = {} if path == "/api/users" else self.start_session(db, row.lastrowid, False)
        self.answer({"user": {"username": name, "role": role}}, 201, headers)

    def save_state(self, db):
        data = self.body(STATE_LIMIT)
        revision = data.get("revision")
        state = data.get("state")
        if type(revision) is not int or not 0 <= revision < 2**63:
            raise RequestError(400, "Revisión del campeonato inválida.")
        if not isinstance(state, dict) or not isinstance(state.get("tournaments"), list) or not state["tournaments"]:
            raise RequestError(400, "El estado debe contener campeonatos.")
        if not all(isinstance(t, dict) and isinstance(t.get("teams", t.get("matches")), list)
                   for t in state["tournaments"]):
            raise RequestError(400, "Los datos del campeonato son inválidos.")
        serialized = encode(state)
        with db:
            saved = db.execute("""UPDATE tournament SET revision=revision+1,
                previous_state=CASE WHEN ? THEN current_state ELSE previous_state END,
                current_state=? WHERE id=1 AND revision=?""", (data.get("backup") is True, serialized, revision))
            if saved.rowcount != 1:
                raise RequestError(409, "Otro administrador actualizó los datos. Recarga antes de continuar.")
            previous = db.execute("SELECT previous_state IS NOT NULL FROM tournament WHERE id=1").fetchone()[0]
        self.answer({"revision": revision + 1, "hasPrevious": bool(previous)})


def initialize(db_path, hostname):
    if not re.fullmatch(r"[a-z0-9-]+\.onrender\.com", hostname):
        raise RuntimeError("Falta el dominio público asignado por Render.")
    with closing(database(db_path)) as db:
        db.executescript(SCHEMA)
        with db:
            db.execute("BEGIN IMMEDIATE")
            if not db.execute("SELECT 1 FROM users LIMIT 1").fetchone():
                try:
                    name, password = credentials({"username": os.getenv("ADMIN_USUARIO"),
                                                  "password": os.getenv("ADMIN_CLAVE")})
                except RequestError as err:
                    raise RuntimeError(err.message) from None
                salt = secrets.token_bytes(16)
                db.execute("INSERT INTO users(username,lookup,role,salt,password_hash) VALUES(?,?,?,?,?)",
                           (name, name.casefold(), "admin", salt, password_hash(password, salt)))
    return Application(db_path, hostname)


if __name__ == "__main__":
    from waitress import serve
    app = initialize(Path("/var/data/torneo.sqlite3"), os.environ.get("RENDER_EXTERNAL_HOSTNAME", ""))
    serve(app, host="0.0.0.0", port=int(os.environ.get("PORT", "10000")),
          threads=4, max_request_body_size=STATE_LIMIT, expose_tracebacks=False)
