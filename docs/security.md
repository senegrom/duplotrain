# Local editor and build security

## Local editor

`duplotrain gui` is a single-user local tool, not an authenticated network service.
It binds only to `127.0.0.1`. Use the printed URL, or `localhost` with
that same port. Do not expose it through a reverse proxy or public interface.

The HTTP layer requires a single, exact loopback Host header on the listening
port, rejects foreign/null/duplicate Origins and cross-site Fetch Metadata, and
requires `application/json` for every POST (even an empty body). It never grants
CORS/preflight access. The JSON-only requirement is intentional CSRF protection
for browsers without Origin or Fetch Metadata: forms and no-cors requests cannot
send this non-simple media type. Local programmatic clients can use JSON
without browser-only headers. These protections do not authenticate other
processes already running on the local machine.

Ambiguous/chunked framing, oversized or truncated bodies, malformed JSON and JSON
nested more than 64 levels deep are rejected before anything is done. The engine
looks at the depth before it parses, on this computer and in the browser alike: a
reader that calls itself for every level would run out of stack, first of all the
small one of a WebAssembly module. Every response, the refusal of a request that
cannot be read included, prohibits framing and MIME sniffing. A rejected request must
leave the entire session unchanged; `tests/desktop/security.test.mjs` verifies this
using real local sockets.

Request bodies have an absolute 10-second read deadline that a client trickling bytes
cannot extend. A rejected body is drained for at most 0.25 s and 64 KiB; the
connection then closes gracefully, flushing its response, sending FIN and discarding
input for at most 0.5 s and 64 KiB, so a client reads the refusal even after chunked,
malformed or late input (`Caller.part` in `desktop/host.blood` gives the reasons). A
response that cannot be written ends the connection: nothing follows a partly written
answer. Regressions send each such body late and still read the status, and check
that the waits are bounded.

Every response closes its connection in that way and says so, a page or a file served
and a refusal alike, with one exception: an editor request the session answered, with
its result or with the state for a stale revision, leaves the connection open for the
next one, for an HTTP/1.1 client that asks for it (`keep-alive` among its
`Connection` options, as browsers send, and no `close`), and for at most ten idle
seconds. A client that does not ask, a script holding on to its connection, is
answered and closed as before: kept unasked, its connection would end under it after
those idle seconds. Its body was read whole, so nothing unread is left on the
connection, and the next request is checked like any first one. A search asks many
times a second: on a connection each, every request left a closed one waiting out its
minutes in the system's tables, thousands at a time; on one connection none is left.
A response leaves in one write, head and body together, on a connection that sends
small segments at once (`TCP_NODELAY`): a body written after its head would wait for
the client to acknowledge the head, which a client waiting for the body puts off. A
client that resets a connection, as a closing browser resets those it kept, ends it
without a report. A request that is neither HTTP/1.1 nor HTTP/1.0, one with a line
that is no header field and one whose head is longer than 128 KiB are refused before
anybody looks at what they ask for.

The listener lets up to 64 callers wait for it. A browser loads the page over six
connections at a time: a server that does not get to accept for some seconds, on a
loaded machine, then answers late. A caller the listener does not keep is refused by
Windows after two seconds, and a page loaded then lacks a script it needs.

The static application has no listener at all: its engine runs in a worker of the
page, with the same rules for every request.

## Reproducible dependency downloads

All workflows use read-only repository tokens, disable checkout credential
persistence, and pin actions to upstream commit SHAs. Two jobs hold more: the Pages
deploy job Pages-write and OIDC tokens, and the job that publishes a release, which
runs for a version tag only, the right to write to the repository. Neither checks out
or runs anything of it. Version comments allow Dependabot to maintain those
pins; weekly it checks them and Playwright, the only npm package here, whose version
and digests `package-lock.json` pins and whose installation runs no scripts. The
Blood compiler comes from its release archive and the Lean workflow's elan from its
own, each compared with a reviewed SHA-256 before it is unpacked or run; Lean also
uses the `lean-toolchain` version and the axiom audit. The compiler fetches one
package of Blood's own, `rational`, at the commit in `package.lock`, and refuses
contents that do not have the digest there. The C library that becomes part of the
ready-made program for Linux is not pinned: it is `musl-dev` as the runner's Ubuntu
has it, which `apt` checks against Ubuntu's signatures.

The static builder downloads nothing: the web app's engine is the committed file
`engine/duplotrain.wasm`. `engine/duplotrain.json` names the compiler's version and
the SHA-256 of the sources and of the file, and `tests/web/engine.test.mjs` fails
when they do not belong together. CI also compiles the sources again and fails when
that gives other bytes than the committed file. The module has no imports: it can
reach neither the network nor the page.

`tests/web/site.test.mjs` checks the page's policy and `tests/web/workflows.test.mjs`
the workflow hardening invariants, both without network access. CI builds and tests
the actual bundle ([editor.md](editor.md#checks-and-deployment)).

## Editor consistency and recoverable saves

Every mutating API route (including the search jobs and restore) requires an integer
`revision` copied from the state the client actually displayed. The local server
answers one request after the other, in one thread, so nothing comes between that
check and the change. Missing, malformed or stale revisions receive HTTP 409 with
`code: "stale_revision"` and the current `state`, without changing the session. The
read-only state request does not require a revision. Non-browser JSON clients must
follow this contract too.

Revisions restart at 0 in every engine process or worker, so the state also
carries a random engine `instance`. The editor sends it with the revision, and
a request naming another instance is stale even at an equal revision; clients
that omit it get the revision check alone. The local server binds its port
without address reuse on Windows, so a second server cannot share it.

The editor refreshes from a conflict response and clears old tools/previews,
but never automatically retries the rejected action against newly indexed
pieces. A conflict from a fresh engine at revision 0, such as a restarted local
server, restores the newest confirmed session there instead of adopting, and
autosaving, the empty one ([editor.md](editor.md#autosave)). Revisions prevent
stale edits; they are not credentials.

Before committing an edit, the session validates its proposed snapshot with the
same layout limits as import/recovery (1,500 pieces and 200 action stones), plus
a byte budget with room for the save/request envelope. This applies to manual
placement, solver candidate application and restore, as well as inventory
changes. An edit that crosses a limit is rejected without changing history,
revision, inventory or saved state. Unlimited inventory does not bypass these
recovery limits. Exporting, removing pieces/stones and undoing remain available.
