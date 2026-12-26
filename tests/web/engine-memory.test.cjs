"use strict";
// A page may stay open all day. What an engine has used for a search or a train analysis it uses again for the next one.
const {test} = require("node:test");
const assert = require("node:assert/strict");
const {ENGINE, load, open} = require("./engine-harness.cjs");

test("an engine needs no more memory after two hundred searches than after one hundred", () => {
  const engine = open(load(ENGINE));
  let revision = 0;
  const ask = (path, body = {}) => {
    const reply = JSON.parse(engine.ask(`/api/${path}`, JSON.stringify({revision, ...body})));
    assert.equal(reply.__error, undefined);
    revision = reply.revision ?? revision;
    return reply;
  };
  const run = (what, body) => {
    let job = ask(`${what}/start`, body);
    while (job.status === "running") job = ask(`${what}/tick`, {job_id: job.job_id});
    return job;
  };
  const hundred = () => {
    for (let round = 0; round < 100; round++) {
      const job = run("search", {max_results: 12, reversing: round % 2 === 1});
      ask("search/publish", {job_id: job.job_id});
      ask("apply", {index: round % 8});
      run("routes", {max_runs: 200});
      ask("undo");
    }
    return engine.size();
  };
  ask("state");
  for (let i = 0; i < 6; i++) ask("attach", {piece: "curve", entry: 0, at: i ? [i - 1, 1] : null});
  // At first the pieces of memory that are free do not always fit. One layout left behind in every round would come to a megabyte.
  const first = hundred(), second = hundred();
  assert.ok(second - first <= 131072, `${first} bytes, then ${second}`);
});
