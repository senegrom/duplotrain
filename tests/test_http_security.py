"""Security regressions over real sockets, without browser/CORS assumptions."""

import http.client
import json
import select
import socket
import time

import pytest

from duplotrain.gui import Session
from duplotrain.validation import MAX_JSON_BYTES
from tests.editor_support import load_adapter, running_server


@pytest.fixture()
def local_editor():
    session = Session()
    session.attach("straight", 0, None)
    with running_server(session) as server:
        yield session, server.server_port


def request(port, method="POST", path="/api/clear", headers=None, body=b"{}", half_close=False):
    if headers is None:
        headers = [("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json")]
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
    try:
        conn.putrequest(method, path, skip_host=True, skip_accept_encoding=True)
        for name, value in headers:
            conn.putheader(name, value)
        if not any(name.lower() == "content-length" for name, _ in headers):
            conn.putheader("Content-Length", str(len(body)))
        conn.endheaders(body)
        # Also makes a deliberately truncated request return EOF, not hang.
        if half_close:
            conn.sock.shutdown(socket.SHUT_WR)
        response = conn.getresponse()
        payload = response.read()
        if response.getheader("Content-Type") == "application/json":
            payload = json.loads(payload)
        return response.status, dict(response.getheaders()), payload
    finally:
        conn.close()


def assert_rejected(local_editor, expected, **kwargs):
    session, port = local_editor
    before = session.state()
    status, headers, payload = request(port, **kwargs)
    assert status == expected
    assert "error" in payload
    assert "Access-Control-Allow-Origin" not in headers
    assert session.state() == before


@pytest.mark.parametrize("origin", [
    "https://attacker.invalid", "null", "http://127.0.0.1:1",
    "https://127.0.0.1:{port}", "http://localhost:{port}",
    "http://127.0.0.1:{port}.attacker.invalid", "http://127.0.0.1:{port}/",
    "http://127.0.0.1:{port} https://attacker.invalid",
])
def test_foreign_or_malformed_origins_cannot_clear(local_editor, origin):
    _, port = local_editor
    assert_rejected(local_editor, 403, headers=[
        ("Host", f"127.0.0.1:{port}"),
        ("Content-Type", "application/json"),
        ("Origin", origin.format(port=port)),
    ])


@pytest.mark.parametrize("media_type", [
    None, "text/plain", "application/x-www-form-urlencoded", "multipart/form-data",
    "application/jsonp", "text/plain; application/json", "",
])
@pytest.mark.parametrize("body", [b"{}", b""])
def test_simple_or_missing_content_type_cannot_clear(local_editor, media_type, body):
    _, port = local_editor
    headers = [("Host", f"127.0.0.1:{port}")]
    if media_type is not None:
        headers.append(("Content-Type", media_type))
    assert_rejected(local_editor, 415, headers=headers, body=body)


@pytest.mark.parametrize("host", [
    None, "attacker.invalid:{port}", "127.0.0.1.attacker.invalid:{port}",
    "127.0.0.1:1", "127.0.0.1", "127.1:{port}", "2130706433:{port}",
    "localhost.attacker.invalid:{port}", "attacker@127.0.0.1:{port}",
    "127.0.0.1:{port}/", "[::1]:{port}",
])
@pytest.mark.parametrize("method,path", [("GET", "/"), ("POST", "/api/clear")])
def test_dns_rebinding_and_invalid_hosts_are_rejected(local_editor, host, method, path):
    _, port = local_editor
    headers = [("Content-Type", "application/json")]
    if host is not None:
        headers.append(("Host", host.format(port=port)))
    # Forwarded headers must not be a way around the actual Host validation.
    headers.append(("X-Forwarded-Host", f"127.0.0.1:{port}"))
    assert_rejected(local_editor, 403, method=method, path=path, headers=headers)


@pytest.mark.parametrize("name,value,status", [
    ("Host", "127.0.0.1:{port}", 403),
    ("Origin", "http://127.0.0.1:{port}", 403),
    ("Content-Type", "application/json", 415),
    ("Content-Length", "2", 409),
    ("Sec-Fetch-Site", "same-origin", 403),
])
def test_duplicate_security_headers_fail_closed(local_editor, name, value, status):
    _, port = local_editor
    headers = [
        ("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json"),
        ("Origin", f"http://127.0.0.1:{port}"), ("Content-Length", "2"),
        ("Sec-Fetch-Site", "same-origin"), (name, value.format(port=port)),
    ]
    assert_rejected(local_editor, status, headers=headers)


@pytest.mark.parametrize("site", ["cross-site", "same-site", "invalid"])
def test_fetch_metadata_is_checked_without_origin(local_editor, site):
    _, port = local_editor
    assert_rejected(local_editor, 403, headers=[
        ("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json"),
        ("Sec-Fetch-Site", site),
    ])


@pytest.mark.parametrize("host", ["127.0.0.1", "localhost"])
@pytest.mark.parametrize("browser_headers", [False, True])
def test_same_origin_and_non_browser_json_clients_work(local_editor, host, browser_headers):
    session, port = local_editor
    headers = [("Host", f"{host}:{port}"), ("Content-Type", "application/json; charset=utf-8")]
    if browser_headers:
        headers += [("Origin", f"http://{host}:{port}"), ("Sec-Fetch-Site", "same-origin")]
    body = json.dumps({"revision": session.revision}).encode()
    assert request(port, headers=headers, body=body)[0] == 200
    assert not session.layout.placements


@pytest.mark.parametrize("path", [
    "/api/clear", "/api/undo", "/api/inventory", "/api/import", "/api/restore",
    "/api/attach", "/api/remove", "/api/search/start", "/api/apply", "/api/stone",
    "/api/join", "/api/unlimited", "/api/add_set", "/api/redo",
    "/api/project/open", "/api/check", "/api/drive", "/api/routes/start",
])
def test_every_mutation_is_guarded_before_dispatch(local_editor, path):
    _, port = local_editor
    assert_rejected(local_editor, 403, path=path, headers=[
        ("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json"),
        ("Origin", "https://attacker.invalid"),
    ])


@pytest.mark.parametrize("length", ["-1", "+2", "two", "2, 2", str(MAX_JSON_BYTES + 1), "9" * 20])
def test_invalid_lengths_cannot_mutate(local_editor, length):
    _, port = local_editor
    assert_rejected(local_editor, 409, headers=[
        ("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json"),
        ("Content-Length", length),
    ])


def test_truncated_body_cannot_mutate(local_editor):
    _, port = local_editor
    assert_rejected(local_editor, 409, half_close=True, headers=[
        ("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json"),
        ("Content-Length", "100"),
    ])


def test_chunked_requests_are_not_silently_treated_as_empty(local_editor):
    _, port = local_editor
    assert_rejected(local_editor, 409, headers=[
        ("Host", f"127.0.0.1:{port}"), ("Content-Type", "application/json"),
        ("Transfer-Encoding", "chunked"),
    ])


@pytest.mark.parametrize("body", [b"not json", b"\xff", b"[" * 2000 + b"]" * 2000])
def test_malformed_or_deep_json_does_not_crash_or_mutate(local_editor, body):
    assert_rejected(local_editor, 409, body=body)


def test_cors_preflight_never_grants_access(local_editor):
    assert_rejected(local_editor, 403, method="OPTIONS")


def test_response_headers_prevent_embedding_and_sniffing(local_editor):
    _, port = local_editor
    for method, path in (("GET", "/"), ("POST", "/api/state")):
        status, headers, _ = request(port, method=method, path=path)
        assert status == 200
        assert headers["X-Content-Type-Options"] == "nosniff"
        assert headers["X-Frame-Options"] == "DENY"
        assert headers["Content-Security-Policy"] == "frame-ancestors 'none'"
        assert headers["Cross-Origin-Resource-Policy"] == "same-origin"
        assert headers["Cache-Control"] == "no-store"
        assert "Access-Control-Allow-Origin" not in headers


def test_get_cannot_mutate(local_editor):
    assert_rejected(local_editor, 404, method="GET")


def test_a_refused_body_is_drained_before_the_refusal_is_sent(monkeypatch):
    """A refused request's declared body is read before the refusal goes out.

    The refusal is decided on the headers alone, but answering then would
    leave the promised body to arrive on a connection being closed. So the
    server first waits, boundedly, for that body; it answers once the body is
    read (or its drain window has passed). The window is widened here so that
    the observation below cannot race it.
    """
    import duplotrain.gui as gui

    handler_for = gui._handler_for

    def patient(session):
        handler = handler_for(session)
        handler.DRAIN_SECONDS = 2.0
        return handler

    monkeypatch.setattr(gui, "_handler_for", patient)
    session = Session()
    session.attach("straight", 0, None)
    before = session.state()
    body = b" " * 1000
    with running_server(session) as server:
        port = server.server_port
        head = (f"POST /api/clear HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
                "Content-Type: application/json\r\nOrigin: https://attacker.invalid\r\n"
                f"Content-Length: {len(body)}\r\n\r\n").encode()
        with socket.create_connection(("127.0.0.1", port), timeout=5) as sock:
            sent = time.monotonic()
            sock.sendall(head)
            # Inside the drain window no answer has come: the body is still due.
            wait = max(0.0, sent + 1.0 - time.monotonic())
            assert select.select([sock], [], [], wait)[0] == []
            sock.sendall(body)
            response = http.client.HTTPResponse(sock, method="POST")
            response.begin()
            payload = json.loads(response.read())
    assert response.status == 403 and "error" in payload
    assert session.state() == before


@pytest.mark.parametrize("head, body, expected", [
    pytest.param("GET / HTTP/1.1\r\nContent-Length: 2\r\n", b"{}", 200, id="page"),
    # A GET promising a body is a mutation attempt: its refusal is read all the same.
    pytest.param("GET /api/clear HTTP/1.1\r\nContent-Length: 2\r\n", b"{}", 404,
                 id="get-mutation"),
    pytest.param("POST /api/clear HTTP/1.1\r\nTransfer-Encoding: chunked\r\n",
                 b"2\r\n{}\r\n0\r\n\r\n", 409, id="chunked"),
    pytest.param("POST /api/clear HTTP/1.1\r\nContent-Length: 2\r\nContent-Length: 2\r\n",
                 b"{}", 409, id="two-lengths"),
    pytest.param("POST /api/clear HTTP/1.1\r\nContent-Length: +2\r\n", b"{}", 409,
                 id="malformed-length"),
    pytest.param("OPTIONS /api/clear HTTP/1.1\r\nContent-Length: 2\r\n", b"{}", 403,
                 id="options"),
])
def test_a_late_body_never_costs_the_client_its_response(local_editor, head, body, expected):
    """The response must survive input that arrives after it was written.

    Without one valid length the server cannot know how much to drain first, and
    a successful GET never expected a body at all. Closing with those bytes
    unread, or receiving them after the close, resets the connection; on Windows
    the reset discards the response before the client reads it. The graceful
    close waits for the client instead, so every framing reads its answer.
    """
    session, port = local_editor
    before = session.state()
    with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
        sock.sendall(
            f"{head}Host: 127.0.0.1:{port}\r\nContent-Type: application/json\r\n\r\n".encode()
        )
        time.sleep(0.1)  # the server has answered, and would have closed, by now
        sock.sendall(body)
        response = http.client.HTTPResponse(sock, method=head.split(" ", 1)[0])
        response.begin()
        response.read()
    assert response.status == expected
    assert session.state() == before


def test_the_graceful_close_is_bounded_when_the_client_never_closes(local_editor):
    _, port = local_editor
    with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
        sock.sendall(f"GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n".encode())
        response = http.client.HTTPResponse(sock, method="GET")
        response.begin()
        assert response.status == 200 and response.read()
        started = time.monotonic()
        # The server's FIN arrives at once; keep our side open and keep talking.
        # It discards that input while it lingers, then must close on its own,
        # after which a send is refused.
        sock.settimeout(3)
        assert sock.recv(1) == b""
        with pytest.raises(OSError):
            while time.monotonic() - started < 3:
                sock.sendall(b"x")
                time.sleep(0.05)
        assert time.monotonic() - started < 2.0


def test_answered_editor_requests_share_a_connection_and_a_refusal_ends_it(local_editor):
    """A search asks some forty times a second. On a connection each, every request
    left a closed one waiting out its minutes in the system's tables, thousands at a
    time; a browser's requests now follow each other on one, for as long as the
    session answers them.
    """
    session, port = local_editor
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
    json_body = {"Content-Type": "application/json", "Connection": "TE, Keep-Alive"}
    try:
        conn.request("POST", "/api/state", b"{}", json_body)
        response = conn.getresponse()
        first = conn.sock
        assert response.status == 200 and response.version == 11
        assert response.getheader("Connection") is None
        assert json.loads(response.read())["revision"] == session.revision
        # An edit, and a stale one answered with the state, on the same connection.
        for body, status in ((b'{"revision": 1}', 200), (b'{"revision": 1}', 409)):
            conn.request("POST", "/api/clear", body, json_body)
            response = conn.getresponse()
            assert response.status == status and response.getheader("Connection") is None
            response.read()
            assert conn.sock is first is not None
        assert not session.layout.placements
        # A refusal says that it closes the connection, and does.
        conn.request("POST", "/api/undo", b'{"revision": 2}',
                     {**json_body, "Origin": "https://attacker.invalid"})
        response = conn.getresponse()
        assert response.status == 403 and response.getheader("Connection") == "close"
        response.read()
        assert conn.sock is None  # told so, the client has closed its end
        assert not session.layout.placements  # the refused undo changed nothing
    finally:
        conn.close()


def test_a_client_that_does_not_ask_keeps_no_connection(local_editor):
    """A script on http.client names no Connection option and reuses its connection
    object. Every answer to it closes, as before any connection was kept, and the
    client connects anew: kept unasked, the connection would be closed under it
    after ten idle seconds, and the request it sent next be lost.
    """
    session, port = local_editor
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
    try:
        for _ in range(3):
            conn.request("POST", "/api/state", b"{}", {"Content-Type": "application/json"})
            response = conn.getresponse()
            assert response.status == 200 and response.getheader("Connection") == "close"
            assert json.loads(response.read())["revision"] == session.revision
            assert conn.sock is None  # closed with the answer; the next request opens another
    finally:
        conn.close()


@pytest.mark.parametrize("head", [
    "POST /api/state HTTP/1.1\r\n",                       # a client that does not ask,
    "POST /api/state HTTP/1.1\r\nConnection: TE\r\n",     # or asks for something else,
    "POST /api/state HTTP/1.0\r\n",                       # one that cannot keep it,
    "POST /api/state HTTP/1.0\r\nConnection: keep-alive\r\n",  # whatever it asks for
    "POST /api/state HTTP/1.1\r\nConnection: close\r\n",  # one that asks to close,
    "POST /api/state HTTP/1.1\r\nConnection: TE, close\r\n",  # among other options
    "POST /api/state HTTP/1.1\r\nConnection: Keep-Alive ,CLOSE\r\n",
    "POST /api/state HTTP/1.1\r\nConnection: keep-alive\r\nConnection: close\r\n",  # or lines
    "GET / HTTP/1.1\r\n",                                 # the page and its files
    "GET /editor.js HTTP/1.1\r\n",
], ids=["not-asked", "asked-for-other-things", "http-1.0", "http-1.0-keep-alive",
        "asked-to-close", "close-among-options", "close-in-any-case",
        "close-on-a-second-line", "page", "asset"])
def test_only_an_answered_editor_request_keeps_its_connection(local_editor, head):
    _, port = local_editor
    request_head = (f"{head}Host: 127.0.0.1:{port}\r\nContent-Type: application/json\r\n"
                    "Content-Length: 2\r\n\r\n" if head.startswith("POST") else
                    f"{head}Host: 127.0.0.1:{port}\r\n\r\n")
    with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
        sock.sendall(request_head.encode() + (b"{}" if head.startswith("POST") else b""))
        started = time.monotonic()
        response = b""
        while chunk := sock.recv(65536):  # to the server's close: no second request fits
            response += chunk
        assert time.monotonic() - started < 2.0
    status_line, _, rest = response.partition(b"\r\n")
    assert status_line.endswith(b" 200 OK")
    headers = rest.split(b"\r\n\r\n", 1)[0].lower()
    assert b"connection: close" in headers


def test_a_client_that_resets_a_kept_connection_ends_it_quietly(monkeypatch):
    """A browser that closes, or is killed, resets the connections it kept.

    That is how most of them end, with the server waiting for a next request: no
    error of the server's, and nothing for it to report on the terminal.
    """
    import struct
    import sys
    import threading

    reported = []
    with running_server(Session()) as server:
        monkeypatch.setattr(server, "handle_error",
                            lambda request, address: reported.append(sys.exc_info()[1]))
        port = server.server_port
        threads = threading.active_count()
        sock = socket.create_connection(("127.0.0.1", port), timeout=3)
        try:
            sock.sendall((f"POST /api/state HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
                          "Connection: keep-alive\r\n"
                          "Content-Type: application/json\r\nContent-Length: 2\r\n\r\n{}")
                         .encode())
            response = http.client.HTTPResponse(sock, method="POST")
            response.begin()
            assert response.status == 200 and response.read()
            assert threading.active_count() == threads + 1  # waiting for the next request
            # Lingering for no time at all makes the close a reset.
            linger = struct.pack("hh" if sys.platform == "win32" else "ii", 1, 0)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, linger)
        finally:
            sock.close()
        deadline = time.monotonic() + 3
        while threading.active_count() > threads and time.monotonic() < deadline:
            time.sleep(0.01)
        assert threading.active_count() == threads
    assert reported == []


def test_a_response_leaves_in_one_write_and_waits_for_no_acknowledgement(monkeypatch):
    """A body written after its head waits, on a kept connection, for the client to
    acknowledge the head, which a client that is waiting for the body puts off:
    tens of milliseconds a request. Head and body leave together, and the
    connection sends small segments at once.
    """
    import io
    from email.message import Message
    from types import SimpleNamespace

    import duplotrain.gui as gui

    def answer(method, path, body=b""):
        handler = object.__new__(gui._handler_for(Session()))
        handler.headers = Message()
        for name, value in (("Host", "127.0.0.1:8137"), ("Content-Type", "application/json"),
                            ("Content-Length", str(len(body)))):
            handler.headers[name] = value
        handler.command, handler.path, handler.request_version = method, path, "HTTP/1.1"
        handler.requestline = f"{method} {path} HTTP/1.1"
        handler.client_address = ("127.0.0.1", 50000)
        handler.server = SimpleNamespace(server_port=8137)
        handler.close_connection = False
        handler.connection = SimpleNamespace(gettimeout=lambda: 10.0, settimeout=lambda _v: None)
        handler.rfile = io.BytesIO(body)
        written = []
        handler.wfile = SimpleNamespace(write=lambda data: written.append(bytes(data)))
        handler._body_bytes_read, handler._body_read_failed = 0, False
        getattr(handler, "do_" + method)()
        return written

    for method, path, body, status in (("POST", "/api/state", b"{}", b"200 OK"),
                                       ("POST", "/api/clear", b"{}", b"409 Conflict"),
                                       ("POST", "/api/nowhere", b"{}", b"409 Conflict"),
                                       ("GET", "/", b"", b"200 OK"),
                                       ("GET", "/editor.js", b"", b"200 OK"),
                                       ("GET", "/api/state", b"", b"404 Not Found")):
        [whole] = answer(method, path, body)
        head, _, payload = whole.partition(b"\r\n\r\n")
        assert head.startswith(b"HTTP/1.1 " + status + b"\r\n"), (method, path)
        assert payload and f"Content-Length: {len(payload)}\r\n".encode() in head + b"\r\n"

    nodelay = []
    handler_for = gui._handler_for

    def spying(session):
        class Spy(handler_for(session)):
            def setup(self):
                super().setup()
                nodelay.append(self.connection.getsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY))

        return Spy

    monkeypatch.setattr(gui, "_handler_for", spying)
    with running_server(Session()) as server:
        port = server.server_port
        assert request(port, path="/api/state")[0] == 200
        # A request older than HTTP/1.0 has no head to answer with: its refusal is the
        # body alone, as before.
        with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
            sock.sendall(b"GET /\r\n\r\n")
            answered = b""
            while chunk := sock.recv(65536):
                answered += chunk
        assert answered == b'{"error":"invalid local editor host"}'
    assert len(nodelay) == 2 and all(nodelay)


def test_a_kept_connection_closes_once_it_idles(monkeypatch):
    import duplotrain.gui as gui

    handler_for = gui._handler_for

    def impatient(session):
        handler = handler_for(session)
        handler.BODY_SECONDS = 0.3
        return handler

    monkeypatch.setattr(gui, "_handler_for", impatient)
    with running_server(Session()) as server:
        port = server.server_port
        with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
            sock.sendall((f"POST /api/state HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
                          "Connection: keep-alive\r\n"
                          "Content-Type: application/json\r\nContent-Length: 2\r\n\r\n{}")
                         .encode())
            response = http.client.HTTPResponse(sock, method="POST")
            response.begin()
            assert response.status == 200 and response.read()
            answered = time.monotonic()
            # Kept, not closed at once; then the server's FIN, with nothing asked.
            assert select.select([sock], [], [], 0.1)[0] == []
            assert sock.recv(1) == b""
            assert 0.2 < time.monotonic() - answered < 2.0


def test_a_kept_connection_starts_every_request_unread(monkeypatch):
    """What one request read of its body is no part of the next one's.

    The drain before a refusal counts what was read of the refused body. On a kept
    connection the count of the request before it, left standing, made a refused
    GET's promised body look read already: answered at once, with the body still
    to come.
    """
    import duplotrain.gui as gui

    handler_for = gui._handler_for

    def patient(session):
        handler = handler_for(session)
        handler.DRAIN_SECONDS = 2.0
        return handler

    monkeypatch.setattr(gui, "_handler_for", patient)
    session = Session()
    body = b"{}" + b" " * 998
    with running_server(session) as server:
        port = server.server_port
        with socket.create_connection(("127.0.0.1", port), timeout=5) as sock:
            sock.sendall((f"POST /api/state HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
                          "Connection: keep-alive\r\nContent-Type: application/json\r\n"
                          f"Content-Length: {len(body)}\r\n\r\n").encode() + body)
            response = http.client.HTTPResponse(sock, method="POST")
            response.begin()
            assert response.status == 200 and response.read()
            sent = time.monotonic()
            sock.sendall((f"GET /api/clear HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
                          f"Content-Length: {len(body)}\r\n\r\n").encode())
            # Inside the drain window no answer has come: that body is still due.
            wait = max(0.0, sent + 1.0 - time.monotonic())
            assert select.select([sock], [], [], wait)[0] == []
            sock.sendall(body)
            response = http.client.HTTPResponse(sock, method="GET")
            response.begin()
            assert response.status == 404 and b"error" in response.read()
            assert response.getheader("Connection") == "close"


def test_callers_wait_for_a_server_that_is_slow_to_accept():
    """A browser loads the page over six connections at a time, a second browser as many.

    While the server's accept loop does not get to run, a starved process, the system
    keeps as many callers as the listen backlog holds and refuses the rest: with
    socketserver's five, a page load lost a script and stayed dead.
    """
    import threading

    from duplotrain.gui import make_server

    server = make_server(Session(), 0)
    port = server.server_port
    callers = []
    try:
        # Nobody accepts yet: the callers of two browsers loading the page all connect and ask.
        for _ in range(12):
            sock = socket.create_connection(("127.0.0.1", port), timeout=3)
            callers.append(sock)
            sock.sendall(f"GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n".encode())
        thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01})
        thread.start()
        try:
            for sock in callers:
                response = http.client.HTTPResponse(sock, method="GET")
                response.begin()
                assert response.status == 200 and b"<canvas" in response.read()
                sock.close()
        finally:
            server.shutdown()
            thread.join(timeout=3)
    finally:
        for sock in callers:
            sock.close()
        server.server_close()


def test_both_hosts_refuse_deep_nesting_before_parsing_it(local_editor):
    # The browser engine's stack overflowed at a few thousand levels and left the
    # runtime unusable; no legitimate request nests more than about ten.
    _, port = local_editor
    deep = {"data": {"format": "duplotrain-layout/1", "placements": [], "x": 0}, "revision": 0}
    text = json.dumps(deep).replace('"x": 0', '"x": ' + "[" * 6000 + "]" * 6000)
    status, _, payload = request(port, path="/api/import", body=text.encode())
    assert status == 409 and "nested more than 64 levels" in payload["error"]
    adapter = load_adapter()
    reply = json.loads(adapter.dispatch("/api/import", text))
    assert "nested more than 64 levels" in reply["__error"]
    # Brackets inside strings are not nesting.
    name = json.dumps({"name": "[" * 500, "revision": 0})
    assert "nested" not in json.loads(adapter.dispatch("/api/clear", name)).get("__error", "")


def test_the_nesting_check_reads_an_unterminated_string_once():
    # A run of escaped quotes that never closes was rescanned from each quote:
    # quadratic, about 17 s for these 64 KB and hours near the 2 MB limit.
    from duplotrain.validation import check_json_depth

    text = '{"name": "' + '\\"' * 32_000
    started = time.process_time()
    check_json_depth(text)
    assert time.process_time() - started < 1.0
    assert "__error" in json.loads(load_adapter().dispatch("/api/clear", text))


@pytest.mark.parametrize("raw", [
    b"HEAD / HTTP/1.1\r\nHost: x\r\n\r\n",
    b"GET / HTTP/1.1\r\n" + b"".join(b"X-%d: y\r\n" % i for i in range(101)) + b"\r\n",
], ids=["unsupported method", "too many headers"])
def test_the_servers_own_error_pages_carry_the_security_headers(local_editor, raw):
    _, port = local_editor
    with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
        sock.sendall(raw)
        response = b""
        while chunk := sock.recv(65536):
            response += chunk
    head = response.split(b"\r\n\r\n", 1)[0].decode("latin-1").lower()
    assert head.startswith("http/1.") and " 200 " not in head.splitlines()[0]
    for header in ("x-content-type-options: nosniff", "x-frame-options: deny",
                   "content-security-policy: frame-ancestors 'none'", "cache-control: no-store"):
        assert header in head
