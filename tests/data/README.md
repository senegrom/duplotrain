# Recorded answers

The engine has replaced a program in Python that gave the same answers to the last byte. These files keep what that program
answered, so that the engine goes on answering so.

| File | What it holds | Who asks |
|---|---|---|
| `searches.jsonl` | loops found in a box, and ways to close a gap, in the order in which they are found, with the number of places searched | `engine/frozen_tests.blood` |
| `layouts.jsonl` | layouts with their open ends, joints, bounds, floor and overlaps | the same |
| `catalogues.jsonl` | catalogue files: what follows from each piece, or the message | the same |
| `numbers.txt` | exact numbers, places, sines, and floats as text | the same |

Everywhere a long text is kept as the first digits of its SHA-256 only. Where an answer differs, the engine of an earlier
commit shows what it used to be.
