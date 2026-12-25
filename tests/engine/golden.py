"""Replay traces on the Python engine and write what the WebAssembly engine must answer.

python golden.py OUT.jsonl TRACES.jsonl...

A trace is {"test": name, "start": snapshot or null, "steps": [[path, body], ...]}. "$rev",
"$instance" and "$job" in a body stand for what the engine said last. Bodies become text here
and stay text: NaN, 1.0 and 1e400 would not survive a JavaScript JSON.parse. A step
["clock", seconds] lets time pass. Answers over 400 characters are kept as a digest; FULL=1
keeps them whole, ONLY=text takes only the traces with this text in their name.
"""

import glob
import hashlib
import json
import os
import sys

from frozen import Clock, adapter


class Play:
    """One engine, and the values a client copies from its replies into the next request."""

    def __init__(self, dispatch, start=None):
        self.dispatch, self.now, self.names = (
            dispatch,
            {"$rev": 0, "$instance": None, "$job": None},
            {},
        )
        self.ask("/api/state", "{}")
        if start is not None:
            self.ask("/api/restore", f'{{"revision":0,"data":{start}}}')

    def ask(self, path, body):
        if path == "clock":
            Clock.seconds += float(body)
            return ""
        for name, value in self.now.items():
            body = body.replace(json.dumps(name), json.dumps(value))
        text = self.dispatch(path, body)
        reply = json.loads(text)
        seen = reply.get("state", reply)
        if "revision" in seen:
            self.now["$rev"] = seen["revision"]
        if "instance" in seen:
            self.now["$instance"] = seen["instance"]
            self.names[seen["instance"]] = "<instance>"
        job = seen.get("job_id") or seen.get("search_job", {}).get("job_id")
        if job:
            self.now["$job"] = job
            self.names.setdefault(job, f"<job {len(self.names)}>")
        for raw in sorted(self.names, key=len, reverse=True):
            text = text.replace(raw, self.names[raw])
        return text


def short(text):
    return (
        text
        if len(text) <= 400 or os.environ.get("FULL")
        else hashlib.sha256(text.encode()).hexdigest()[:16]
    )


def compact(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(",", ":"))


if __name__ == "__main__":
    asked = size = 0
    with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as out:
        for path in [p for name in sys.argv[2:] for p in sorted(glob.glob(name))]:
            for line in open(path, encoding="utf-8"):
                trace = json.loads(line)
                if os.environ.get("ONLY", "") not in trace["test"]:
                    continue
                start = None if trace["start"] is None else compact(trace["start"])
                play, steps = Play(adapter().dispatch, start), []
                for where, body in trace["steps"]:
                    text = play.ask(where, compact(body))
                    asked += 1
                    size += len(text)
                    steps.append([where, compact(body), short(text)])
                out.write(
                    json.dumps({"test": trace["test"], "start": start, "steps": steps}) + "\n"
                )
    print(sys.version.split()[0], asked, "requests,", round(size / 1e6, 1), "MB of replies")
