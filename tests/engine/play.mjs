// Hold an engine against the golden answers: node play.mjs ENGINE.mjs GOLDEN.jsonl [PART OF A TRACE'S NAME]
// ENGINE.mjs exports `async create()`, a fresh engine {dispatch(path, bodyText) -> replyText, clock(seconds)}.
import { createHash } from "node:crypto";
import { createReadStream } from "node:fs";
import { resolve } from "node:path";
import { createInterface } from "node:readline";
import { pathToFileURL } from "node:url";
const { create } = await import(pathToFileURL(resolve(process.argv[2])));
const digest = text => createHash("sha256").update(text).digest("hex").slice(0, 16);
let traces = 0, requests = 0;
const wrong = [];
for await (const line of createInterface({ input: createReadStream(process.argv[3]) })) {
  const { test, start, steps } = JSON.parse(line);
  if (!test.includes(process.argv[4] ?? "")) continue;
  const engine = await create(), names = new Map(), now = { $rev: 0, $instance: null, $job: null };
  const ask = (path, body) => {
    if (path === "clock") { engine.clock(Number(body)); return ""; }
    for (const [name, value] of Object.entries(now)) body = body.replaceAll(JSON.stringify(name), () => JSON.stringify(value));
    let text = engine.dispatch(path, body);
    const reply = JSON.parse(text), seen = reply.state ?? reply, job = seen.job_id ?? seen.search_job?.job_id;
    if ("revision" in seen) now.$rev = seen.revision;
    if ("instance" in seen) { now.$instance = seen.instance; names.set(seen.instance, "<instance>"); }
    if (job) { now.$job = job; if (!names.has(job)) names.set(job, `<job ${names.size}>`); }
    // The longest first: a job's id may begin with the instance's.
    for (const raw of [...names.keys()].sort((a, b) => b.length - a.length)) text = text.replaceAll(raw, names.get(raw));
    return text;
  };
  traces++;
  try {
    ask("/api/state", "{}");
    if (start !== null) ask("/api/restore", `{"revision":0,"data":${start}}`);
  } catch (error) { wrong.push(`${test}: does not start: ${error.message}`); continue; }
  for (const [i, [path, body, wanted]] of steps.entries()) {
    let text;
    try { text = ask(path, body); } catch (error) { text = `no answer: ${error.message}`; }
    requests++;
    if (text === wanted || (text.length > 400 && digest(text) === wanted)) continue;
    let at = 0;
    while (at < text.length && text[at] === wanted[at]) at++;
    const around = whole => `${at > 60 ? "…" : ""}${whole.slice(Math.max(0, at - 60), at + 100)}`;
    wrong.push(`${test} step ${i}: ${path} ${body.slice(0, 200)}\n` + (/^[0-9a-f]{16}$/.test(wanted) ?
      `   wanted a long answer with digest ${wanted}; see it whole with FULL=1 (golden.py)\n   got    ${text.slice(0, 160)}` :
      `   first difference at character ${at}\n   wanted ${around(wanted)}\n   got    ${around(text)}`));
    break;  // what follows would only repeat the difference
  }
}
console.log(`${traces} traces, ${requests} requests, ${wrong.length} traces differ`);
for (const text of wrong.slice(0, 10)) console.log(text);
process.exit(wrong.length ? 1 : 0);
