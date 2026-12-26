# Recorded answers

duplotrain began as a Python program. The engine and the program in Blood have replaced it, and were held to the same
answers to the last byte. These files keep a part of those answers, so that a change that was not meant shows. They say
what the answers were, not why they are right: that is what the other tests are for.

| File | What it holds | Who asks |
|---|---|---|
| `searches.jsonl` | loops found in a box, and ways to close a gap, in the order in which they are found, with the number of places searched | `engine/frozen_tests.blood` |
| `layouts.jsonl` | layouts with their open ends, joints, bounds, floor and overlaps | the same |
| `catalogues.jsonl` | catalogue files: what follows from each piece, or the message | the same |
| `numbers.txt` | exact numbers, places, sines, and floats as text | the same |
| `sessions.jsonl.br` | requests to the page's engine, one editing session a line, with the answers | `tests/web/engine-sessions.test.cjs` |
| `commands.jsonl` | files, then command lines with what they print, how they end and what they write | `tests/desktop/commands.test.mjs` |
| `desktop-requests.json.gz` | odd and damaged HTTP requests to the local editor, with its answers | `tests/desktop/recorded.test.mjs` |
| `pictures.json.gz` | every mark that a picture is made of, and some cuts out of finished pictures | `desktop/recorded_tests.blood` |

Where a long text would take too much room there is only the beginning of its SHA-256: `#` and twelve digits in the files
for the engine, four digits in the sessions (with sixteen for each session as a whole), `sha256` and sixteen digits in the
command lines. A name such as `test_solver::test_loops_come_shortest_first` is that of the Python test that asked first.

## Where they come from

The Python program answered most of them on 25 and 26 December 2026, with the sines and cosines of musl in place of its own
machine's. Its last version is commit 378db21 of this repository, under `src/duplotrain`. The questions are those that its
tests asked, faults and limits written down by hand, and random ones; of many alike only a few were kept. The Python had no
commands `networks` and `perfect`: their lines come from the functions of its library, put together in the same way. What
the program does in another way on purpose has the program's own answers.

## After a change that was meant

An answer that is another one now is first of all a finding: look at it before you keep it. Then every test but that of the
sessions helps in the same way: it leaves the present answers beside the file, as `searches.jsonl.new` and so on. Compare
the two and put the new one in the place of the old one. New questions go into the old file first, without their answers:

- **The four files of the engine** (`blood test engine/frozen_tests.blood`): a line with an empty answer,
  `{"case":"...","box":{"curve":12},"wish":{"fewest":4},"limits":[20000,25,400],"stop":""}` in the searches, `"json":""` as
  the first answer in the layouts, `"error":""` or `"ids":"","pieces":[["mine",{"ports":"","body":""}]]` in the catalogues
  (each piece with what is to be written down of it), the question and ` = ` in the numbers. The first line of the searches
  and of the layouts lists pieces of their own; `"own":[3]` takes the fourth.
- **The command lines** (`node --test tests/desktop/commands.test.mjs`, on Windows, where they were recorded): a line
  `{"args":["check","half.json"]}`, with `"env":{"COLUMNS":"40"}` and `"before":["w/out/loop_01.json"]` if it needs them. A
  line `{"file":"NAME","text":"..."}` lays a file for them.
- **The requests to the editor** (`node --test tests/desktop/recorded.test.mjs`): a row `[request, []]`.
- **The pictures** (`blood test desktop/recorded_tests.blood`): an entry with `name`, `title`, `layout`, an empty list of
  `marks` and `cuts`, and `catalogue` if it has pieces of its own. Look at a few of the pictures themselves.
- **The sessions**: `node tests/web/engine-harness.cjs OLD.wasm` shows where the present engine answers otherwise than an
  older one, both answers in full. `--write` puts the present answers into the file, and `--write MORE.jsonl` adds sessions:
  one a line, `{"test":"...","start":null,"steps":[["/api/state","{}"]]}`.
