# The program

`duplotrain` on the desktop: the command line, the search for closed networks and
perfect track, pictures, and the local editor. It uses the
[engine](../engine/README.md) as a package, and besides it only what comes with
Blood.

## Where things are

| File | What it does |
|---|---|
| `main.blood`, `options.blood`, `commandline.blood` | starts the command that was asked for; all commands and their options; how a command line is read |
| `help.blood`, `nearest.blood`, `expand.blood`, `paths.blood` | help and answers to wrong use; which name a mistyped one may have been; `~` and patterns on Windows; names of files |
| `solve.blood`, `commands.blood`, `hunts.blood` | `solve` and `demo`; `pieces`, `sets`, `check`, `classify` and `render`; `networks` and `perfect` |
| `scoring.blood`, `gaps.blood`, `curve.blood` | how nice a loop is; near misses; a layout as a curve in space: how long it is, and which are the same |
| `ladder.blood`, `teardrop.blood` | where a layout stands on the looping ladder; which teardrop sends the train back, and the dogbone |
| `networks.blood`, `perfect.blood` | the search for closed networks; the three ways to perfect track |
| `drawing.blood`, `picture.blood`, `letters.blood`, `letters_data.blood` | a layout as a list of what is painted; pictures and their files; writing as outlines |
| `pixels.blood`, `png.blood`, `svg.blood`, `pdf.blood` | outlines on pixels; the three kinds of files |
| `editor.blood`, `host.blood`, `http.blood`, `page.blood` | `gui`; the editor's server, one thread for everybody; HTTP; the page's files as data |
| `screen.blood`, `marked.blood`, `highlight.blood`, `table.blood`, `cells.blood`, `numbers.blood` | what goes to the terminal: its width and colours, broken lines, tables |
| `files.blood`, `written.blood` | JSON files, read and written |

The tests of a file stand beside it, as `NAME_tests.blood`; those that ask the
finished program are in `tests/desktop/`.

What is worth knowing before a change:

- Help pages, messages and tables follow the Python libraries click and rich, down to
  where a line breaks. That is why comments name them; their notices are in
  `LICENSE-terminal.txt`.
- `page.blood` is written by `node scripts/build-page.mjs`. Run it after every
  change to the page; a test tells when it was forgotten.
- The engine's rules hold here too: whole numbers trap on overflow, and nothing that
  a user can type or load may lead there.

The letters in pictures are from the font DejaVu Sans; its licence is in
`LICENSE-dejavu.txt`. How outlines are painted follows the library Anti-Grain Geometry,
whose notice is in `LICENSE-agg.txt`.
