"use strict";
const {test} = require("node:test");
const assert = require("node:assert/strict");
const {harness, scene, track} = require("./reliability-harness.cjs");
const clean = x => JSON.parse(JSON.stringify(x));
const turn = () => new Promise(resolve => setImmediate(resolve));
const candidate = (index, revision = 7) => ({index, revision,
  exact: true, gap: 0, kind: "loop", added: {curve: 6}, size_cm: [50, 50], open_stubs: 0,
  preview: {format: "duplotrain-preview/1", base_count: 0, base_revision: revision, placements: []}});
const job = (extra = {}) => ({job_id: "job-A", revision: 7, status: "running", stage: "plain track",
  searched: 32, found: 0, page: 0, sort: "discovery", candidates: [], complete: false,
  max_pieces: 26, resumable: true, can_harden: true, ...extra});
const route = (extra = {}) => ({job_id: "route-A", revision: 7, status: "running", scope: "all",
  runs: 1, required_runs: "4", step_limited_runs: 0, total_drivable: 3, best: null,
  counterexample: null, classification: null, complete: false, ...extra});
function app(overrides = {}) {
  const state = scene([], 7);
  state.open_ends = [[0, 0], [5, 1]];
  return harness({state, events: true, overrides: {setTimeout: fn => { fn(); return 1; },
    redraw() {}, ...overrides}});
}

for (const value of ["0,0,1", "0,0,0,1", "0,0,Infinity,1", "0,0,,1", "0,0,1000001,1"]) {
  test(`room input rejects ${value} before any API call`, async () => {
    const h = app(); h.el("room-bounds").value = value;
    await h.run("startInteractiveSearch(null,null)");
    assert.equal(h.calls.length, 0);
    assert.match(h.notices.at(-1).text, /Rectangles/);
  });
}

test("preferences use centimetres in controls and millimetres in the validated API", () => {
  const h = app(); h.el("room-bounds").value = "-10,-20,200,300";
  h.el("keep-out").value = "1,2,3,4\n\n5,6,7,8";
  const options = clean(h.run("readSearchOptions()"));
  assert.deepEqual(options.room, [-100,-200,2000,3000]);
  assert.deepEqual(options.keep_out, [[10,20,30,40],[50,60,70,80]]);
  h.context.options = options; h.run("restoreSearchOptions(options)");
  assert.deepEqual(clean(h.run("readSearchOptions()")), options);
  h.el("keep-out").value = Array(33).fill("1,2,3,4").join("\n");
  assert.throws(() => h.run("readSearchOptions()"), /32/);
});

test("room input reads the placeholder's minus sign", () => {
  const h = app(); h.el("room-bounds").value = "\u2212200, \u2212200, 200, 200";
  assert.deepEqual(clean(h.run("readSearchOptions()")).room, [-2000, -2000, 2000, 2000]);
});

test("excluded categories change next-search options, never inventory", async () => {
  const h = app(); h.context.S.palette = [
    {id: "custom-junction", name: "Junction", junction: true, category: "track"},
    {id: "custom-bridge", name: "Bridge", category: "bridge"},
    {id: "straight", name: "Straight", junction: false, category: "track"},
  ];
  const before = clean(h.context.S.inventory);
  await h.el("avoid-junctions").click(); await h.el("avoid-bridges").click();
  assert.deepEqual(clean(h.run("readSearchOptions().exclude")), ["custom-bridge", "custom-junction"]);
  assert.deepEqual(clean(h.context.S.inventory), before); assert.equal(h.calls.length, 0);
  await h.el("reset-exclusions").click(); assert.deepEqual(clean(h.run("readSearchOptions().exclude")), []);
});

test("project saved-change indicator includes optional search restrictions and reversion", () => {
  const h = app(); h.run("markProjectSaved(projectSnapshot())");
  h.el("room-bounds").value = "-100,-100,100,100"; h.run("updateProjectStatus()");
  assert.match(h.el("project-status").textContent, /^Changed/);
  assert.deepEqual(clean(h.run("projectSnapshot().preferences.search.options.room")), [-1000,-1000,1000,1000]);
  h.el("room-bounds").value = ""; h.run("updateProjectStatus()");
  assert.match(h.el("project-status").textContent, /^Unchanged/);
});

test("streamed suggestions cannot apply before pause publishes their exact revision", async () => {
  const calls = []; let finishTick, ticks = 0, h;
  const pending = new Promise(resolve => { finishTick = resolve; });
  const preview = job({found: 1, candidates: [candidate(0)]});
  h = app({api: async (path, body) => {
    calls.push({path, body: clean(body)});
    if (path.endsWith("/start")) return job();
    if (path.endsWith("/tick")) return ++ticks === 1 ? preview : pending;
    if (path.endsWith("/pause")) return {...preview, status: "paused"};
    if (path.endsWith("/publish")) return {...h.context.S, revision: 8,
      search_job: {...preview, status: "paused", revision: 8, candidates: [candidate(0, 8)]}};
    throw new Error("Unexpected API: " + path);
  }});
  const before = clean(h.context.S.snapshot);
  const search = h.run("startInteractiveSearch(null,null)");
  await turn();
  assert.equal(ticks, 2);
  h.run('selectedCandidate="7:0"; renderCandidates()');
  const row = h.run("candidateRows[0]"); assert.equal(row.apply.disabled, true);
  await row.apply.listeners.click();
  assert.ok(!calls.some(c => c.path === "/api/apply"));
  h.run("requestJobPause()"); finishTick(preview); await search;
  h.run("renderCandidates()");
  assert.equal(h.run("interactiveJob.status"), "paused");
  assert.equal(h.context.S.revision, 8);
  assert.equal(h.run("selectedCandidate"), "8:0");
  assert.equal(h.run("candidateRows[0].apply.disabled"), false);
  assert.deepEqual(clean(h.context.S.snapshot), before);
  assert.ok(calls.some(c => c.path === "/api/search/pause"));
  assert.ok(calls.some(c => c.path === "/api/search/publish"));
  assert.ok(!calls.some(c => /restore|undo|restart/.test(c.path)));
});

test("Find more continues the same job with a stable candidate index, separate from harder", async () => {
  const calls = []; let h;
  h = app({api: async (path, body) => {
    calls.push({path, body: clean(body)});
    if (path.endsWith("/continue")) return job({found: 16, status: "results_ready", candidates: [candidate(0)]});
    if (path.endsWith("/publish")) return {...h.context.S, revision: 8,
      search_job: job({revision: 8, found: 16, status: "results_ready", candidates: [candidate(0,8)]})};
    throw new Error(path);
  }});
  h.context.initial = job({status: "results_ready", found: 8, candidates: [candidate(0)]});
  h.run("interactiveJob=initial; renderJobControls(); selectedCandidate='7:0'");
  await h.el("find-more").click();
  assert.equal(calls[0].path, "/api/search/continue");
  assert.equal(calls[0].body.job_id, "job-A"); assert.equal(calls[0].body.harder, false);
  assert.equal(h.run("interactiveJob.found"),16);
  assert.equal(h.el("max-pieces").value,"26");
  assert.equal(h.run("selectedCandidate"), "8:0");
});

test("paging and sorting use stable engine indices, never the page-local row", async () => {
  const calls = [];
  const h = app({api: async (path, body) => {
    calls.push({path, body: clean(body)});
    return job({status: "results_ready", found: 16, page: body.page, candidates: [candidate(13)]});
  }});
  h.context.initial = job({status: "results_ready", found: 16, candidates: [candidate(0)]});
  h.run("interactiveJob=initial"); h.el("candidate-sort").value="footprint";
  await h.run("searchPageTo(1)");
  assert.equal(calls[0].body.page,1); assert.equal(calls[0].body.sort,"footprint");
  const row=h.run("candidateRows[0]"); await row.show.click(); await row.apply.click();
  assert.equal(calls[1].path,"/api/apply"); assert.equal(calls[1].body.index,13);
});

test("failed tick drops unpublished preview indices instead of enabling stale Apply", async () => {
  let ticks=0;
  const h=app({api:async path=> {
    if (path.endsWith("/start")) return job();
    if (path.endsWith("/tick") && ++ticks===1) return job({found:1,candidates:[candidate(42)]});
    throw new Error("Worker failed");
  }});
  h.context.older = {revision: 7, status: "published", found: 1, page: 0, sort: "discovery",
    candidates: [candidate(0)]};
  h.run("publishedPage = older");
  assert.equal(h.run("visibleCandidates().length"), 1);
  await h.run("startInteractiveSearch(null,null)");
  assert.equal(h.run("interactiveJob"),null);
  assert.equal(h.run("selectedCandidate"),null);
  // Starting the job withdrew the older suggestions; none return as applicable.
  assert.deepEqual(clean(h.run("visibleCandidates()")),[]);
  assert.equal(h.run("candidateRows.length"),0);
  assert.match(h.notices.at(-1).text,/Worker failed/);
});

test("an old tick cannot replace imported/restarted content even with reused revision", async () => {
  let finish;
  const h=app({api: async path => path.endsWith("/start") ? job() :
    new Promise(resolve=>{finish=resolve;})});
  const pending=h.run("startInteractiveSearch(null,null)"); await turn();
  h.run("clearInteractiveState(); S={...S,snapshot:{replacement:true}}");
  finish(job({status:"results_ready",found:1,candidates:[candidate(0)]})); await pending;
  assert.equal(h.run("interactiveJob"),null); assert.equal(h.context.S.snapshot.replacement,true);
});

test("route analysis labels incomplete bounds and loads the selected witness only", async () => {
  let traceBody;
  const h=app({testTrain:async ()=>{traceBody={start:h.el("train-start").value,
    switches:clean(h.run("initialSwitches"))};}});
  h.context.report={job_id:"route-A",revision:7,status:"limited",scope:"selected",runs:3,
    required_runs:"64",step_limited_runs:0,total_drivable:83,
    best:{start:[0,0],switch_states:{5:2,6:2},visited:57,cycle_visited:26},counterexample:null,
    complete:false,classification:null};
  h.run("routeAnalysis=report; showRouteAnalysis()");
  const text=h.el("route-report").children.map(c=>c.textContent).join(" ");
  assert.match(text,/among completed runs so far/); assert.match(text,/No universal verdict/);
  assert.match(text,/57 \/ 83/); assert.match(text,/26 visited in the repeating cycle/);
  await h.el("route-witness").click();
  assert.equal(traceBody.start,"[0,0]"); assert.deepEqual(traceBody.switches,{5:2,6:2});
});

test("Load counterexample loads the counterexample's start and switches, not the best route", async () => {
  let traceBody;
  const h = app({testTrain: async () => { traceBody = {start: h.el("train-start").value,
    switches: clean(h.run("initialSwitches"))}; }});
  h.context.report = route({status: "complete", complete: true,
    best: {start: [0, 0], switch_states: {5: 1}, visited: 3, cycle_visited: 3},
    counterexample: {start: [2, 1], switch_states: {5: 2}, visited: 1, cycle_visited: 0},
    classification: {looping: false, completely_looping: false, perfectly_looping: false}});
  h.run("routeAnalysis = report; showRouteAnalysis()");
  assert.equal(h.el("route-counterexample").hidden, false);
  await h.el("route-counterexample").click();
  assert.deepEqual(traceBody, {start: "[2,1]", switches: {5: 2}});
});

test("Pause stops a route analysis at its next checkpoint and offers Resume", async () => {
  const paths = []; let h, ticks = 0;
  h = app({api: async path => {
    paths.push(path);
    if (path === "/api/routes/start") return route();
    if (path === "/api/routes/pause") return route({runs: 2, status: "paused"});
    if (path !== "/api/routes/tick") throw new Error("Unexpected API: " + path);
    if (++ticks === 1) h.el("route-pause").click();  // pressed while the first tick runs
    return ticks < 4 ? route({runs: 1 + ticks}) : route({status: "complete", complete: true});
  }});
  await h.run('startRouteAnalysis("all")');
  assert.deepEqual(paths, ["/api/routes/start", "/api/routes/tick", "/api/routes/pause"]);
  assert.equal(h.run("routeAnalysis.status"), "paused");
  assert.equal(h.el("route-pause").hidden, true);
  assert.equal(h.el("route-resume").hidden, false);
});

test("paused preview uses its captured constraints rather than newer draft controls", () => {
  const drawn = [];
  const h = app({worldToScreen: (x, y) => [x, y], screenBoundsVisible: () => true,
    readSearchOptions() { throw new Error("draft controls must not determine a saved search overlay"); }});
  h.context.paint = {save() {}, restore() {}, setLineDash() {}, strokeRect(...box) { drawn.push(box); }};
  h.context.snapshot = job({options: {room: [0, 0, 100, 200], keep_out: [], exclude: []}, status: "paused"});
  h.run("interactiveJob = snapshot; ctx = paint; drawFloorConstraints(); renderJobControls()");
  assert.deepEqual(drawn, [[0, 200, 100, 200]]);
  assert.match(h.el("search-report").textContent, /changed controls apply to a new search/);
});

for (const [finished, message] of [
  [{complete: false}, /within these limits\. A closure may still exist/],
  [{complete: true}, /No completion fits the remaining inventory/],
  [{complete: true, reason: "impossible: those ends differ by 58 mm in height"}, /differ by 58 mm/],
]) {
  test(`a search without results says why: ${message.source.slice(0, 30)}`, async () => {
    let h;
    const done = job({status: "exhausted", found: 0, resumable: false, ...finished});
    h = app({api: async path => {
      if (path.endsWith("/start")) return done;
      if (path.endsWith("/publish")) return {...h.context.S, revision: 8, search_job: {...done, revision: 8}};
      throw new Error("Unexpected API: " + path);
    }});
    await h.run("startInteractiveSearch(null,null)");
    assert.match(h.notices.at(-1).text, message);
    assert.equal(h.notices.at(-1).kind, "err");
  });
}

test("Close the loop and Search harder ignore clicks before state loads and during work", async () => {
  const calls = [];
  const h = app({api: async (path, body) => { calls.push([path, body.harder]); throw new Error("refused"); }});
  // A paused search of the shown revision, which Search harder, Find more and
  // Resume would continue: only the loading and busy guards can refuse them.
  h.context.paused = job({status: "paused", found: 8});
  h.run("interactiveJob = paused");
  for (const setup of ["S = null", "S = {revision: 7, open_ends: []}; apiBusy = true", "apiBusy = false; jobLoop = true"]) {
    h.run(setup);
    for (const id of ["solve", "expand-search", "find-more", "resume-search"]) await h.el(id).click();
  }
  assert.deepEqual(calls, []);
  h.run("jobLoop = false");
  await h.el("expand-search").click();
  assert.deepEqual(calls, [["/api/search/continue", true]]);
});

test("the busy state holds through a whole search instead of flickering per tick", async () => {
  const state = scene([], 7); state.open_ends = [[0, 0], [5, 1]];
  let body = null, ticks = 0; const gaps = [];
  const h = harness({state, events: true, omit: ["api"], overrides: {redraw() {},
    // nextJobTurn yields here between ticks: the controls must stay busy.
    setTimeout: fn => { if (body) gaps.push(body.classes.has("busy")); fn(); return 1; }}});
  body = h.context.document.body;
  h.context.window.duplotrainApi = async path => {
    if (path.endsWith("/start")) return job();
    if (path.endsWith("/tick")) return ++ticks < 3 ? job({searched: 32 * ticks}) :
      job({status: "results_ready", found: 1, candidates: [candidate(0)]});
    return {...h.context.S, revision: 8, search_job: job({status: "results_ready", revision: 8, found: 1})};
  };
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(ticks, 3);
  assert.deepEqual(gaps, [true, true]);
  assert.equal(body.classes.has("busy"), false);
});

test("a hidden tab runs a job's ticks back to back, a visible one yields a timer turn between them", async () => {
  // A hidden tab clamps timers to one a second, and each engine reply has returned to
  // the event loop already: there a timer between ticks would only slow the job down.
  // Here the tab goes to the background after the search's first turn.
  for (const [hidden, turns] of [[false, 4], [true, 1]]) {
    let ticks = 0, timers = 0, h;
    h = app({setTimeout: fn => { timers++; fn(); return 1; }, api: async path => {
      if (path === "/api/search/start") return job();
      if (path === "/api/search/tick") {
        h.context.document.hidden = hidden && ticks > 0;  // from the second tick on
        return ++ticks < 3 ? job({searched: 32 * ticks}) :
          job({status: "results_ready", found: 1, candidates: [candidate(0)]});
      }
      if (path === "/api/search/publish") return {...h.context.S, revision: 8,
        search_job: job({status: "results_ready", revision: 8, found: 1})};
      if (path === "/api/routes/start") return route({revision: 8});
      if (path === "/api/routes/tick") return ++ticks < 6 ? route({revision: 8, runs: ticks}) :
        route({revision: 8, status: "complete", complete: true});
      throw new Error("Unexpected API: " + path);
    }});
    await h.run("startInteractiveSearch(null, null)");
    await h.run('startRouteAnalysis("all")');
    assert.deepEqual([ticks, timers], [6, turns], hidden ? "hidden tab" : "visible tab");
    assert.equal(h.run("routeAnalysis.status"), "complete");
  }
});

test("Close all gaps asks for exact, non-reversing joins whatever the pair settings say", async () => {
  const bodies = [];
  const h = app({api: async (path, body) => { bodies.push(clean(body)); throw new Error("stop"); }});
  h.el("reversing").checked = true; h.el("slop").value = 5;
  await h.el("close-all").click();
  await h.el("solve").click();
  assert.deepEqual(bodies.map(b => [b.all_gaps, b.reversing, b.slop]), [[true, false, 0], [false, true, 5]]);
});

test("a ranking chosen while a search runs applies from its next tick, on the first page", async () => {
  const calls = []; let ticks = 0, h;
  h = app({api: async (path, body) => {
    calls.push({path, body: clean(body)});
    if (path.endsWith("/resume")) return job({found: 16, page: 1});
    if (path.endsWith("/tick")) {
      if (++ticks === 1) { h.el("candidate-sort").value = "pieces"; h.el("candidate-sort").fire("change"); }
      return ticks < 2 ? job({found: 16}) : job({status: "results_ready", found: 16});
    }
    if (path.endsWith("/publish")) return {...h.context.S, revision: 8,
      search_job: job({revision: 8, status: "results_ready", found: 16, sort: body.sort})};
    throw new Error("Unexpected API: " + path);
  }});
  h.context.paused = job({status: "paused", found: 16, page: 1});
  h.run("interactiveJob = paused; searchPage = 1");
  await h.run("continueSearch(false, true)");
  assert.deepEqual(calls.map(c => [c.path.split("/").pop(), c.body.page, c.body.sort]),
    [["resume", 1, "discovery"], ["tick", 1, "discovery"], ["tick", 0, "pieces"], ["publish", 0, "pieces"]]);
});

test("a ranking chosen while a page of cards is fetched is asked for once it arrives, from the first page", async () => {
  // The busy editor drops a change of the Rank select made while a page request runs;
  // the cards must still follow the select, and a new ranking starts on its first page.
  const state = scene([], 7); state.open_ends = [[0, 0], [5, 1]];
  const asked = []; let answer;
  const h = harness({state, events: true, omit: ["api"], overrides: {redraw() {}}});
  h.context.window.duplotrainApi = (_path, body) => {
    asked.push([body.page, body.sort]);
    const reply = job({status: "results_ready", found: 24, page: body.page,
      candidates: [candidate(body.sort === "pieces" ? 5 : 16)]});
    return asked.length > 1 ? reply : new Promise(resolve => { answer = () => resolve(reply); });
  };
  h.context.shown = job({status: "results_ready", found: 24, page: 1, candidates: [candidate(8)]});
  h.run("interactiveJob = shown; searchPage = 1; renderJobControls()");
  h.el("candidate-next").click();  // to the third page of three
  const rank = h.el("candidate-sort");
  rank.value = "pieces"; rank.fire("change");  // while that page is fetched
  assert.deepEqual(asked, [[2, "discovery"]]);
  answer(); await turn();
  assert.deepEqual(asked, [[2, "discovery"], [0, "pieces"]]);
  assert.equal(h.run("searchPage"), 0);
  assert.equal(h.run("candidateRows[0].candidate.index"), 5);
});

test("between its ticks a running search refuses other actions and keeps the engine", async () => {
  const state = scene([], 7); state.open_ends = [[0, 0], [5, 1]];
  const paths = []; let h, ticks = 0, tried = null;
  h = harness({state, events: true, omit: ["api"], overrides: {redraw() {},
    setTimeout: fn => {
      // The first gap between ticks: a label click on sandbox, then Check layout.
      if (h?.run("jobLoop") && !tried) {
        const box = h.el("unlimited"); box.checked = true;
        tried = Promise.all([box.fire("change", {target: box}), h.run("checkLayout()")]);
      }
      fn(); return 1;
    }}});
  h.context.window.duplotrainApi = async path => {
    paths.push(path);
    if (path.endsWith("/start")) return job();
    if (path.endsWith("/tick")) return ++ticks < 3 ? job({searched: 32 * ticks}) :
      job({status: "results_ready", found: 1, candidates: [candidate(0)]});
    if (path.endsWith("/publish")) return {...h.context.S, revision: 8,
      search_job: job({status: "results_ready", revision: 8, found: 1})};
    throw new Error("Unexpected API: " + path);
  };
  await h.run("startInteractiveSearch(null, null)");
  await tried;
  assert.deepEqual(paths, ["/api/search/start", "/api/search/tick", "/api/search/tick",
    "/api/search/tick", "/api/search/publish"]);
  assert.equal(h.run("interactiveJob.status"), "results_ready");
  assert.equal(h.el("unlimited").checked, false);
  assert.ok(h.notices.some(n => /pause it first/.test(n.text)));
});

test("a tick made stale by another tab's edit says why the search stopped", async () => {
  const state = scene([], 7); state.open_ends = [[0, 0], [5, 1]];
  const h = harness({state, events: true, omit: ["api"], overrides: {setTimeout: fn => { fn(); return 1; }}});
  h.context.window.duplotrainApi = async path => {
    if (path.endsWith("/start")) return job();
    const error = new Error("The layout changed in another window; nothing was applied.");
    error.code = "stale_revision"; error.state = scene([], 9);
    throw error;
  };
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(h.run("interactiveJob"), null);
  assert.equal(h.context.S.revision, 9);
  assert.match(h.notices.at(-1).text, /changed in another window/);
  assert.equal(h.notices.at(-1).kind, "err");
});

test("a failed route tick ends the analysis instead of leaving Pause without a job", async () => {
  let ticks = 0;
  const h = app({api: async path => {
    if (path === "/api/routes/start") return route();
    if (++ticks === 1) return route({runs: 2});
    throw new Error("Worker failed");
  }});
  await h.run('startRouteAnalysis("all")');
  assert.equal(h.run("routeAnalysis"), null);
  assert.equal(h.el("route-pause").hidden, true);
  assert.equal(h.el("route-report").textContent, "");
  assert.match(h.notices.at(-1).text, /Worker failed/);
});

test("Search harder leaves with the paused search a route analysis replaces", async () => {
  const h = app({api: async path => {
    if (path === "/api/routes/start") return route({status: "complete", complete: true});
    throw new Error("Unexpected API: " + path);
  }});
  h.context.paused = job({status: "paused", found: 8});
  h.run("interactiveJob = paused; renderJobControls()");
  assert.equal(h.el("expand-search").hidden, false);
  await h.run('startRouteAnalysis("all")');
  assert.equal(h.el("expand-search").hidden, true);
});

test("publishing a search keeps the train start, switches and trace made on its layout", async () => {
  const piece = (name, x, ports) => ({name, width: 40, lines: [[[x, 0, 0], [x + 128, 0, 0]]],
    mid: [x + 64, 0], stone_marks: [], ports: ports.map((p, i) => ({port: i, name: p, x: x + 128 * i,
      y: 0, deg: 0, open: true, sealed: false}))});
  const state = revision => ({...scene([piece("straight", 0, ["a", "b"]),
    piece("switch", 200, ["stem", "left", "right"])], revision), open_ends: [[0, 0], [1, 2]],
    train_switches: [{placement: 1, default: 1, options: [{port: 1, name: "left"}, {port: 2, name: "right"}]}]});
  let h;
  h = harness({state: state(7), events: true, overrides: {setTimeout: fn => { fn(); return 1; },
    api: async path => {
      if (path === "/api/drive") return {revision: h.context.S.revision, steps: [[1, 0, 2], [0, 1, 0]],
        terminal: null, cycle_start: 0, period: 2, outcome: "endless", reversals: 0,
        visited_drivable: [0, 1], drivable_count: 2, complete: true, unvisited: [], cycle_pieces: [0, 1]};
      if (path === "/api/search/start") return job();
      if (path === "/api/search/tick") return job({status: "results_ready", found: 1});
      if (path === "/api/search/publish") return {...state(8), search_job: job({revision: 8,
        status: "results_ready", found: 1})};
      throw new Error("Unexpected API: " + path);
    }}});
  h.run("redraw()");
  h.el("train-start").value = "[1,1]"; h.el("train-start").fire("change");
  const control = h.el("train-switches").children[0].children[0];
  control.value = "2"; control.fire("change");
  h.el("piece-select").value = "1";
  await h.run("testTrain()");
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(h.context.S.revision, 8);
  assert.equal(h.el("train-start").value, "[1,1]");
  assert.deepEqual(clean(h.run("initialSwitches")), {1: 2});
  assert.equal(h.el("piece-select").value, "1");
  assert.equal(h.run("trainTrace.revision"), 8);
  h.el("train-step").click();
  assert.equal(h.run("trainStep"), 0);
  // The same switch control still accepts a change on the new revision.
  control.value = "1"; control.fire("change");
  assert.deepEqual(clean(h.run("initialSwitches")), {1: 1});
});

test("a paused search reports the pause, never a failure to find", async () => {
  let h, ticks = 0;
  h = app({api: async path => {
    if (path.endsWith("/start")) return job();
    if (path.endsWith("/tick")) { if (++ticks === 1) h.el("pause-search").click(); return job({searched: 64}); }
    if (path.endsWith("/pause")) return job({status: "paused"});
    if (path.endsWith("/publish")) return {...h.context.S, revision: 8, search_job: job({status: "paused", revision: 8})};
    throw new Error("Unexpected API: " + path);
  }});
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(h.notices.at(-1).text, "Search paused. Resume continues it.");
  assert.notEqual(h.notices.at(-1).kind, "err");
});

for (const [status, extra, offered] of [
  ["direct_join", {found: 1, resumable: false, can_harden: false}, []],
  ["exhausted", {found: 3, resumable: false, complete: true, can_harden: false}, []],
  ["limited", {found: 3, resumable: false}, ["Search harder"]],
  ["result_cap", {found: 50, resumable: false, can_harden: false}, []],
  ["results_ready", {found: 8}, ["Find more", "Search harder"]],
]) {
  test(`a finished search names only the controls it offers: ${status}`, async () => {
    let h;
    const done = job({status, candidates: [candidate(0)], ...extra});
    h = app({api: async path => {
      if (path.endsWith("/start")) return done;
      if (path.endsWith("/publish")) return {...h.context.S, revision: 8, search_job: {...done, revision: 8}};
      throw new Error("Unexpected API: " + path);
    }});
    await h.run("startInteractiveSearch(null, null)");
    const text = h.notices.at(-1).text;
    assert.match(text, /alternative\(s\) found/);
    for (const [name, id] of [["Find more", "find-more"], ["Search harder", "expand-search"]]) {
      assert.equal(text.includes(name), offered.includes(name), text);
      assert.equal(!h.el(id).hidden, offered.includes(name), id);
    }
  });
}

test("a search pauses with its one Pause, a route analysis with its own", async () => {
  const h = app();
  const pauses = () => ["pause-search", "route-pause"].filter(id => !h.el(id).hidden);
  h.context.running = job({found: 3, candidates: [candidate(0)]});
  h.run("interactiveJob = running; jobLoop = true; renderJobControls()");
  assert.deepEqual(pauses(), ["pause-search"]);
  await h.el("pause-search").click();
  assert.equal(h.run("jobPauseRequested"), true);
  h.run("jobPauseRequested = false; jobLoop = false; renderJobControls()");
  await h.el("pause-search").click();  // a stale click after the search stopped
  assert.equal(h.run("jobPauseRequested"), false);
  h.context.analysis = route();
  h.run("interactiveJob = null; routeAnalysis = analysis; renderJobControls()");
  assert.deepEqual(pauses(), ["route-pause"]);
});

test("Check layout rows still focus their pieces after a search publishes", async () => {
  let h, focused = 0;
  const report = {revision: 7, connector_closed: false, open_ends: [[0, 0]], joint_issues: [],
    overlaps: [[0, 1]], overlap_check_complete: true, missing: [], provisional: [], model_note: "m"};
  h = app({focusPieces: () => { focused++; }, api: async path => {
    if (path === "/api/check") return report;
    if (path.endsWith("/start")) return job();
    if (path.endsWith("/tick")) return job({status: "results_ready", found: 1, candidates: [candidate(0)]});
    if (path.endsWith("/publish"))
      return {...h.context.S, revision: 8, search_job: job({status: "results_ready", found: 1, revision: 8})};
    throw new Error("Unexpected API: " + path);
  }});
  await h.run("checkLayout()");
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(h.context.S.revision, 8);  // publication: a new revision of the same layout
  h.el("diagnostics").children.find(c => c.tag === "button").fire("click");
  assert.equal(focused, 1);
});

test("route analysis waits for a layout to start from", () => {
  const h = app();
  h.run("S.layout.placements = []; S.open_ends = []; navigationRevision = null; renderNavigation()");
  assert.equal(h.el("route-best").disabled, true);
  assert.equal(h.el("route-all").disabled, true);
});

for (const [name, code] of [["Find more", "interactiveJob = done; continueSearch()"],
                            ["a route analysis", 'startRouteAnalysis("all")']]) {
  test(`${name} ends an unfinished end pick`, async () => {
    let h;
    h = app({api: async path => {
      if (path.endsWith("/continue")) return job({status: "results_ready", found: 16});
      if (path.endsWith("/publish"))
        return {...h.context.S, revision: 8, search_job: job({revision: 8, status: "results_ready", found: 16})};
      if (path === "/api/routes/start") return route({status: "complete", complete: true});
      throw new Error("Unexpected API: " + path);
    }});
    h.context.done = job({status: "results_ready", found: 8});
    h.run('selectTool({pick: {stage: "grow", grow: null}})');
    await h.run(code);
    assert.equal(h.run("pickMode"), null);
    assert.ok(!h.notices.some(notice => /Pick the end/.test(notice.text)));
  });
}

test("a job the engine no longer holds withdraws its controls", async () => {
  const h = app({api: async () => { throw new Error("Search expired after 20 minutes of inactivity; start again"); }});
  h.context.paused = job({status: "paused", found: 8});
  h.run("interactiveJob = paused; renderJobControls()");
  await h.el("resume-search").click();
  assert.match(h.notices.at(-1).text, /expired/);
  assert.equal(h.run("interactiveJob"), null);
  assert.deepEqual(["find-more", "resume-search", "expand-search"].filter(id => !h.el(id).hidden), []);
});

for (const [name, code] of [
  ["Close the loop", "startInteractiveSearch(null, null)"],
  ["Find more", "interactiveJob = paused; continueSearch()"],
  ["a route analysis", 'startRouteAnalysis("all")'],
  ["Test train", 'el("train-start").value = "[0,0]"; testTrain()'],
]) {
  test(`${name} refused by another tab's edit says why`, async () => {
    const state = scene([], 7); state.open_ends = [[0, 0], [5, 1]];
    const h = harness({state, events: true, omit: ["api"], overrides: {setTimeout: fn => { fn(); return 1; }}});
    h.run("interactionRevision = 7");
    h.context.window.duplotrainApi = async () => {
      const error = new Error("The session changed in another tab. Your action was not applied.");
      error.code = "stale_revision"; error.state = scene([], 9);
      throw error;
    };
    h.context.paused = job({status: "paused", found: 8});
    await h.run(code);
    assert.equal(h.context.S.revision, 9);
    assert.match(h.notices.at(-1).text, /changed in another tab/);
    assert.equal(h.notices.at(-1).kind, "err");
  });
}

test("hovering a card keeps its ghost while the search ticks on", () => {
  const h = app();
  const ghost = index => ({...candidate(index), preview: {...candidate(index).preview, placements: [{n: index}]}});
  h.context.running = job({found: 2, candidates: [ghost(0), ghost(1)]});
  h.run("interactiveJob = running; renderCandidates()");
  h.el("cands").children[1].fire("pointerenter", {pointerType: "mouse"});
  h.run("interactiveJob = {...running, searched: 64}; renderCandidates()");  // the next tick
  assert.equal(h.run("preview.placements[0].n"), 1);
  h.el("cands").children[1].fire("pointerleave");
  assert.equal(h.run("preview"), null);
});

test("a search's reason is shown beside the alternatives it did find", () => {
  const h = app();
  const reason = "Some closures would make the session too large to save; they are not offered.";
  h.context.done = job({status: "exhausted", found: 3, reason, resumable: false, can_harden: false});
  assert.match(h.run("searchOutcome(done)"), /3 alternative\(s\) found.*too large to save/);
});

// An engine with sixteen suggestions behind the editor's own api(), answering as
// the real one does: every page names its ranking ("pieces" reverses discovery
// order), a publication's state carries the job's page, any other state the first
// page of what was published, and once the search is gone (a train analysis
// replaced it, or a tick failed) a page request is answered from what the search
// published. `hold` keeps one route's answer back until release(), which answers
// it, or refuses it with `refuse`.
function engine(hold = null, {failTick = false, refuse = false} = {}) {
  const calls = [];
  let gone = false, held = null, published = false;
  const state = scene([], 7); state.open_ends = [[0, 0], [5, 1]];
  const h = harness({state, events: true, omit: ["api"],
    overrides: {redraw() {}, setTimeout: fn => { fn(); return 1; }}});
  const order = sort => [...Array(16).keys()].sort((a, b) => sort === "pieces" ? b - a : a - b);
  const page = (body, revision) => ({found: 16, page: body.page ?? 0, sort: body.sort,
    candidates: order(body.sort).slice((body.page ?? 0) * 8, (body.page ?? 0) * 8 + 8)
      .map(i => candidate(i, revision))});
  const answer = (path, body) => {
    if (path === "/api/search/start") return job({sort: "discovery"});
    if (path === "/api/search/continue") return job({revision: 8, found: 16, page: body.page, sort: body.sort});
    if (path === "/api/search/tick") {
      if (failTick && published) { gone = true; throw new Error("Worker failed"); }
      return job({revision: h.context.S.revision, status: "results_ready", ...page(body, h.context.S.revision)});
    }
    if (path === "/api/search/publish") {
      published = true;
      return {...h.context.S, revision: 8,
        search_job: job({revision: 8, status: "results_ready", ...page(body, 8)})};
    }
    if (path === "/api/search/page") return gone ? {revision: 8, status: "published", ...page(body, 8)} :
      job({revision: 8, status: "results_ready", ...page(body, 8)});
    if (path === "/api/routes/start") { gone = true; return route({revision: 8}); }
    if (path === "/api/routes/tick") return route({revision: 8, status: "complete", complete: true});
    if (path === "/api/check") return {revision: 8, connector_closed: false, open_ends: [], joint_issues: [],
      overlaps: [], overlap_check_complete: true, missing: [], provisional: [], model_note: "m"};
    if (path === "/api/drive") return {revision: 8, steps: [], terminal: null, cycle_start: null, period: null,
      outcome: "dead end", reversals: 0, visited_drivable: [], drivable_count: 1, complete: true,
      unvisited: [], cycle_pieces: []};
    if (path === "/api/apply") return {...scene([], 9), open_ends: []};
    // An unchanged count: the state as it is, naming the suggestions by their first page.
    if (path === "/api/inventory") return {...h.context.S,
      search_job: {revision: 8, status: "published", ...page({sort: "discovery"}, 8)}};
    throw new Error("Unexpected API: " + path);
  };
  h.context.window.duplotrainApi = (path, body) => {
    calls.push([path.replace("/api/", ""), body.page, body.sort, body.index, body.revision]);
    // A held request is answered, or refused, when the test releases it.
    if (path === hold) return new Promise((resolve, reject) => {
      held = () => refuse ? reject(Object.assign(new Error("refused"), {refused: true}))
        : resolve(answer(path, body));
    });
    try { return Promise.resolve(answer(path, body)); } catch (error) { return Promise.reject(error); }
  };
  return {h, calls, release: () => held()};
}
const shown = h => h.run("visibleCandidates().map(c => c.index).join()");

test("publication asks for one page and keeps it as the page shown", async () => {
  const {h, calls} = engine();
  await h.run("startInteractiveSearch(null, null)");
  assert.deepEqual(calls.find(c => c[0] === "search/publish").slice(0, 3), ["search/publish", 0, "discovery"]);
  assert.equal(h.run("visibleCandidates().length"), 8);
  assert.equal(h.run("publishedPage === interactiveJob"), true);
  await h.run("searchPageTo(1)");
  assert.equal(h.run("publishedPage === interactiveJob && visibleCandidates() === interactiveJob.candidates"), true);
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
});

const told = (revision, found = 16) => ({revision, status: "published", found, page: 0, sort: "discovery",
  candidates: [...Array(Math.min(8, found)).keys()].map(i => candidate(i, revision))});

test("a tab holding no page of the session's suggestions shows the one a state names", async () => {
  // After a reload, or when another tab ran the search, the state is all this tab
  // knows of them: their first page, in discovery order.
  const {h, calls} = engine();
  h.el("candidate-sort").value = "pieces";
  h.context.told = told(7);
  h.run("searchPage = 3");  // where this tab stood in suggestions long withdrawn
  h.run("S.search_job = told; adoptPublishedPage(); renderCandidates(); renderJobControls()");
  assert.equal(h.context.S.search_job, undefined);  // a reply's news, read once
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  assert.equal(h.el("candidate-sort").value, "discovery");  // the ranking shown
  // No search is this tab's to continue; the pages are asked for without one.
  assert.equal(h.el("find-more").hidden && h.el("expand-search").hidden, true);
  h.context.window.duplotrainApi = async (path, body) => {
    calls.push([path.replace("/api/", ""), body.page, body.sort, "job_id" in body && body.job_id !== undefined]);
    return {...told(7), page: body.page, sort: body.sort,
      candidates: [...Array(8).keys()].map(i => candidate(i + 8 * body.page))};
  };
  await h.el("candidate-next").click();
  assert.deepEqual(calls.at(-1), ["search/page", 1, "discovery", false]);
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
});

test("redrawing a state shows the published page it names", () => {
  const state = scene([], 7);
  state.search_job = told(7, 9);
  const h = harness({state, events: true});
  h.run("redraw()");
  assert.equal(h.run("publishedPages().found"), 9);
  assert.equal(h.run("candidateRows.length"), 8);
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  assert.equal(h.el("candidate-next").hidden, false);
});

for (const [name, setup] of [
  ["a search of its own", "interactiveJob = {job_id: 'job-A', revision: 7, candidates: []}"],
  ["a published page of its own", "publishedPage = {revision: 7, page: 1, sort: 'pieces', found: 16, candidates: []}"],
  ["nothing, and the page is of another revision", "S.search_job.revision = 6"],
]) {
  test(`a state's page is not taken by a tab holding ${name}`, () => {
    const {h} = engine();
    h.context.told = told(7);
    h.el("candidate-sort").value = "pieces";
    h.run(`S.search_job = told; ${setup}; adoptPublishedPage()`);
    assert.equal(h.context.S.search_job, undefined);
    assert.equal(h.run("publishedPage === told"), false);
    assert.equal(h.el("candidate-sort").value, "pieces");
  });
}

test("an obsolete publication cannot replace a newer editor session", async () => {
  let release;
  const h = app({api: () => new Promise(resolve => { release = resolve; })});
  h.context.done = job({status: "results_ready", found: 8});
  h.run("interactiveJob = done; jobSequence = 3");
  const publishing = h.run("publishSearch(3)");
  h.run("jobSequence = 4; S = {...S, revision: 12, candidates: []}");
  release({...h.context.S, revision: 8, candidates: [], search_job: job({revision: 8})});
  await publishing;
  assert.equal(h.context.S.revision, 12);
});

for (const [name, end] of [["a train analysis replaced the search", 'startRouteAnalysis("all")'],
                           ["a Find more tick failed", "continueSearch()"]]) {
  test(`published pages stay reachable and rankable once ${name}`, async () => {
    const {h, calls} = engine(null, {failTick: name.includes("tick")});
    await h.run("startInteractiveSearch(null, null)");
    await h.run("searchPageTo(1)");
    await h.run(end);
    assert.equal(h.run("interactiveJob"), null);
    assert.equal(shown(h), "8,9,10,11,12,13,14,15");
    assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
    assert.equal(h.el("candidate-prev").hidden, false);
    assert.equal(h.el("find-more").hidden, true);
    await h.el("candidate-prev").click();
    assert.deepEqual(calls.at(-1).slice(0, 3), ["search/page", 0, "discovery"]);
    assert.equal(shown(h), "0,1,2,3,4,5,6,7");
    assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
    h.el("candidate-sort").value = "pieces"; h.el("candidate-sort").fire("change"); await turn();
    assert.deepEqual(calls.at(-1).slice(0, 3), ["search/page", 0, "pieces"]);
    assert.equal(shown(h), "15,14,13,12,11,10,9,8");
    // The stable index applies, at the published revision.
    const row = h.run("candidateRows[2]"); await row.show.click(); await row.apply.click();
    assert.deepEqual(calls.at(-1).slice(0, 1).concat(calls.at(-1).slice(3)), ["apply", 13, 8]);
  });
}

test("a page asked of a search the engine let go shows what it published, and says so", async () => {
  // Twenty idle minutes end a search: the engine answers from what it published.
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  h.context.window.duplotrainApi = async (path, body) => ({revision: 8, status: "published", found: 16,
    page: body.page, sort: body.sort,
    candidates: [...Array(8).keys()].map(i => candidate(i + 8 * body.page, 8))});
  await h.el("candidate-next").click();
  assert.equal(h.run("interactiveJob"), null);
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
  assert.equal(h.el("find-more").hidden, true);
  assert.match(h.notices.at(-1).text, /^This search has ended; its suggestions stay/);
  // Paging what was published, with no search held, says nothing more.
  const said = h.notices.length;
  await h.el("candidate-prev").click();
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.notices.length, said);
});

for (const [name, end] of [["a train analysis replaces the search", 'startRouteAnalysis("all")'],
                           ["a Find more tick fails", "continueSearch()"]]) {
  test(`a state of the same revision keeps the page shown and its pager when ${name}`, async () => {
    const {h} = engine(null, {failTick: name.includes("tick")});
    await h.run("startInteractiveSearch(null, null)");
    await h.run("searchPageTo(1)");
    h.el("count").value = "017";
    await h.run('submitInventory("straight", el("count"), false)');
    // The reply names the first page; this tab keeps the second, which it shows.
    assert.equal(h.context.S.search_job.page, 0);
    h.run("adoptPublishedPage()");
    assert.equal(h.context.S.search_job, undefined);
    await h.run(end);
    assert.equal(h.run("interactiveJob"), null);
    assert.equal(shown(h), "8,9,10,11,12,13,14,15");
    assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
    await h.el("candidate-prev").click();
    assert.equal(shown(h), "0,1,2,3,4,5,6,7");
    assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  });
}

test("another engine's state at the same revision number drops the kept page", async () => {
  // A restarted engine counts revisions afresh: its 8 is not the search's 8.
  const {h} = engine();
  h.run('S.instance = "A"');
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  h.context.window.duplotrainApi = async () => {
    throw Object.assign(new Error("The session changed in another tab."), {code: "stale_revision",
      state: {...scene([], 8), instance: "B", open_ends: [[0, 0], [5, 1]]}});
  };
  await h.run("checkLayout()");
  assert.equal(h.context.S.instance, "B");
  assert.equal(h.run("publishedPages()"), null);
  assert.equal(shown(h), "");
});

test("a search the engine still holds after a lost tick is published before its pages are shown", async () => {
  // The tick's answer never arrived, so the page gave the search up; the engine
  // ran on and holds sixteen more suggestions it has not published.
  const {h, calls} = engine();
  await h.run("startInteractiveSearch(null, null)");
  h.context.window.duplotrainApi = async (path, body) => {
    calls.push([path.replace("/api/", ""), body.page, body.sort, body.index, body.revision]);
    const held = revision => job({revision, status: "results_ready", found: 32, page: body.page,
      sort: body.sort, candidates: [...Array(32).keys()].slice(body.page * 8, body.page * 8 + 8)
        .map(i => candidate(i, revision))});
    if (path === "/api/search/continue") return job({revision: 8, found: 16});
    if (path === "/api/search/tick") throw new Error("Failed to fetch");
    if (path === "/api/search/page") return held(8);
    if (path === "/api/search/publish")
      return {...h.context.S, revision: 9, candidates: [], search_job: held(9)};
    throw new Error("Unexpected API: " + path);
  };
  await h.run("continueSearch()");
  assert.equal(h.run("interactiveJob"), null);
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  const before = calls.length;
  // The publication redraws the page, and with it the editor's ordinary line.
  h.context.redraw = () => h.run('status("6 pieces, 2 open end(s)")');
  await h.el("candidate-next").click();
  assert.deepEqual(calls.slice(before).map(c => c.slice(0, 2)), [["search/page", 1], ["search/publish", 1]]);
  assert.equal(h.context.S.revision, 9);
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 4");
  assert.equal(h.run("visibleCandidates().every(c => c.revision === S.revision)"), true);
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  // The search is in hand again, and the line says where it stands, as its end would.
  assert.deepEqual([h.el("status").textContent, h.el("status").className],
    ["32 alternative(s) found \u2014 preview and apply. Find more resumes this search; " +
     "Search harder raises its limits.", ""]);
  // A page of a search that never left the hand leaves the line alone.
  h.run('status("Previewing")');
  await h.el("candidate-prev").click();
  assert.equal(h.el("status").textContent, "Previewing");
});

test("a publication lost on the way leaves the page with what was published, and the next page asks again", async () => {
  // Two faults: a tick's answer is lost, then the publication the next page asks
  // for. The engine holds 32 suggestions and has published 16.
  const {h, calls} = engine();
  await h.run("startInteractiveSearch(null, null)");
  let publications = 0;
  h.context.window.duplotrainApi = async (path, body) => {
    calls.push([path.replace("/api/", ""), body.page, body.sort, body.index, body.revision]);
    const held = revision => job({revision, status: "results_ready", found: 32, page: body.page,
      sort: body.sort, candidates: [...Array(32).keys()].slice(body.page * 8, body.page * 8 + 8)
        .map(i => candidate(i, revision))});
    if (path === "/api/search/continue") return job({revision: 8, found: 16});
    if (path === "/api/search/tick") throw new Error("Failed to fetch");
    if (path === "/api/search/page") return held(8);
    if (path === "/api/search/publish") {
      if (++publications === 1) throw new Error("The publication never arrived");
      return {...h.context.S, revision: 9, search_job: held(9)};
    }
    throw new Error("Unexpected API: " + path);
  };
  await h.run("continueSearch()");
  assert.match(h.notices.at(-1).text, /Failed to fetch/);
  await h.el("candidate-next").click();
  assert.match(h.notices.at(-1).text, /publication never arrived/);
  // No search in hand that holds more than was published: the page shown is still
  // the first of the sixteen, and Find more needs the search back first.
  assert.equal(h.run("interactiveJob"), null);
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  assert.equal(h.el("find-more").hidden, true);
  assert.equal(h.run("searchPage"), 0);
  assert.equal(h.run("visibleCandidates().every(c => c.revision === S.revision)"), true);
  // The same page is asked for again, and this time its publication arrives.
  const before = calls.length;
  await h.el("candidate-next").click();
  assert.deepEqual(calls.slice(before).map(c => c.slice(0, 2)), [["search/page", 1], ["search/publish", 1]]);
  assert.equal(h.context.S.revision, 9);
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 4");
  assert.equal(h.run("visibleCandidates().every(c => c.revision === S.revision)"), true);
});

test("a publication the engine refuses withdraws the suggestions it would have replaced", async () => {
  // A tick's answer is lost; before the next page's publication arrives, another
  // tab's new search has withdrawn everything, and the engine refuses it.
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  h.context.window.duplotrainApi = async (path, body) => {
    if (path === "/api/search/continue") return job({revision: 8, found: 16});
    if (path === "/api/search/tick") throw new Error("Failed to fetch");
    if (path === "/api/search/page")
      return job({revision: 8, status: "results_ready", found: 32, page: body.page, sort: body.sort,
        candidates: [...Array(8).keys()].map(i => candidate(8 + i, 8))});
    throw Object.assign(new Error("This search is no longer active; start a new search"), {refused: true});
  };
  await h.run("continueSearch()");
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  await h.el("candidate-next").click();
  assert.match(h.notices.at(-1).text, /no longer active/);
  assert.equal(h.run("interactiveJob || publishedPage"), null);
  assert.equal(shown(h), "");
  assert.equal(h.el("candidate-next").hidden && h.el("find-more").hidden, true);
});

test("a page request that succeeds takes down the error of the one that failed", async () => {
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  const summary = h.notices.at(-1).text;
  assert.match(summary, /16 alternative\(s\) found/);
  const answering = h.context.window.duplotrainApi;
  h.context.window.duplotrainApi = async () => { throw new Error("Failed to fetch"); };
  await h.el("candidate-next").click();
  assert.deepEqual([h.el("status").textContent, h.el("status").className], ["Failed to fetch", "err"]);
  // Asked again, the page arrives: the line says what the search found, as before.
  h.context.window.duplotrainApi = answering;
  await h.el("candidate-next").click();
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  assert.deepEqual([h.el("status").textContent, h.el("status").className], [summary, ""]);
  // A line that reports no error is left alone by a page that arrives, and so is an
  // error no failed request wrote: a joint warning, input that is still wrong.
  for (const [text, kind] of [["Previewing a suggestion", ""],
                              ["1 joint(s) need attention. Joint #7 \u2194 #8: planar gap.", "err"],
                              ["Rectangles use xmin, ymin, xmax, ymax in cm, with positive area.", "err"]]) {
    h.context.told = [text, kind];
    h.run("status(...told)");
    await h.el(shown(h).startsWith("8") ? "candidate-prev" : "candidate-next").click();
    assert.deepEqual([h.el("status").textContent, h.el("status").className], [text, kind]);
  }
  // Nor does the request's error give way once something else has taken the line.
  h.context.window.duplotrainApi = async () => { throw new Error("Failed to fetch"); };
  await h.el("candidate-next").click();
  h.run('status("Remove tool")');
  h.context.window.duplotrainApi = answering;
  await h.el("candidate-next").click();
  assert.equal(h.el("status").textContent, "Remove tool");
  h.run('status("Failed to fetch", "err")');  // the same words, of something else, later
  await h.el("candidate-prev").click();
  assert.deepEqual([h.el("status").textContent, h.el("status").className], ["Failed to fetch", "err"]);
});

test("a search that found nothing keeps its red line when a page request succeeds after a failed one", async () => {
  // The line the search's end wrote comes back as it was: an error where it found nothing.
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  const nothing = {...job({revision: 8, status: "done", found: 0, complete: true, resumable: false,
    can_harden: false}), candidates: []};
  h.context.nothing = nothing;
  h.run("interactiveJob = publishedPage = nothing; status(searchOutcome(nothing), 'err')");
  const summary = h.el("status").textContent;
  assert.match(summary, /No completion fits/);
  h.context.window.duplotrainApi = async () => { throw new Error("Failed to fetch"); };
  await h.run("searchPageTo(0)");
  assert.equal(h.el("status").textContent, "Failed to fetch");
  h.context.window.duplotrainApi = async (path, body) => ({...nothing, sort: body.sort});
  await h.run("searchPageTo(0)");
  assert.deepEqual([h.el("status").textContent, h.el("status").className], [summary, "err"]);
});

test("with no search held, a request's error over the published pages gives way to the editor's line", async () => {
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  h.run("interactiveJob = null");
  h.context.window.duplotrainApi = async () => {
    throw Object.assign(new Error("The session changed in another tab."), {code: "stale_revision"});
  };
  await h.el("candidate-next").click();
  assert.deepEqual([h.el("status").textContent, h.el("status").className],
                   ["The session changed in another tab.", "err"]);
  h.context.window.duplotrainApi = async (path, body) => ({...told(8), page: body.page,
    sort: body.sort, candidates: [...Array(8).keys()].map(i => candidate(i + 8 * body.page, 8))});
  await h.el("candidate-next").click();
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  assert.notEqual(h.el("status").className, "err");
  assert.doesNotMatch(h.el("status").textContent, /another tab|alternative/);
});

for (const [what, failure] of [
  ["lost on the way", () => new Error("Failed to fetch")],
  ["the engine refuses", () => Object.assign(
    new Error("This search is no longer active; start a new search"), {refused: true})]]) {
  test(`a tick ${what} takes the previewed suggestion's ghost off the canvas`, async () => {
    const {h} = engine();
    await h.run("startInteractiveSearch(null, null)");
    h.context.window.duplotrainApi = async path => {
      if (path === "/api/search/continue") return job({revision: 8, found: 16});
      throw failure();
    };
    const painted = [];
    h.context.draw = () => painted.push(h.run("preview"));
    h.run("selectedCandidate = `${S.revision}:${visibleCandidates()[1].index}`; renderCandidates(); draw()");
    assert.notEqual(painted.at(-1), null);
    await h.run("continueSearch()");
    // The selection went with the search; the canvas is painted again, without it.
    assert.equal(h.run("selectedCandidate"), null);
    assert.equal(painted.at(-1), null);
    assert.match(h.notices.at(-1).text, /Failed to fetch|no longer active/);
    assert.equal(shown(h), "0,1,2,3,4,5,6,7");  // what was published stays listed
  });
}

for (const change of ["interactiveJob.revision = 99", 'publishedPage.job_id = "other"',
                      "publishedPage.revision = 99", "publishedPage = null"]) {
  test(`an unpublished or stale page never replaces the kept one: ${change}`, async () => {
    const {h} = engine();
    await h.run("startInteractiveSearch(null, null)");
    h.run(`interactiveJob = {...interactiveJob, candidates: [{index: 9}]};
      ${change}; retainPublishedPage()`);
    assert.equal(h.run("publishedPage === interactiveJob"), false);
  });
}

test("a new search withdraws the published pager with the suggestions", async () => {
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  h.context.window.duplotrainApi = async path => {
    if (path === "/api/search/start") return job({revision: 8, sort: "discovery"});
    return new Promise(() => {});  // the new search's first tick never answers
  };
  h.run("startInteractiveSearch(null, null)"); await turn();
  assert.equal(h.run("publishedPage"), null);
  assert.equal(h.run("visibleCandidates().length"), 0);
  assert.equal(h.run("publishedPages()"), null);
});

test("a refused page of this tab's own search withdraws it and its suggestions; a lost request keeps both", async () => {
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  const answering = h.context.window.duplotrainApi;
  h.context.window.duplotrainApi = async () => { throw new Error("Failed to fetch"); };
  await h.el("candidate-next").click();
  assert.equal(h.run("interactiveJob.job_id"), "job-A");
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.el("find-more").hidden, false);
  assert.match(h.notices.at(-1).text, /Failed to fetch/);
  h.context.window.duplotrainApi = answering;  // the server answers again: the page is asked for anew
  await h.el("candidate-next").click();
  assert.equal(shown(h), "8,9,10,11,12,13,14,15");
  // Another tab's new search has withdrawn the suggestions: the engine refuses the page.
  h.context.window.duplotrainApi = async () => {
    throw Object.assign(new Error("This search is no longer active; start a new search"), {refused: true});
  };
  // A suggestion is previewed: its ghost is on the canvas.
  const painted = [];
  h.context.draw = () => painted.push(h.run("preview"));
  h.run("selectedCandidate = `${S.revision}:${visibleCandidates()[0].index}`; renderCandidates(); draw()");
  assert.notEqual(painted.at(-1), null);
  await h.el("candidate-prev").click();
  assert.equal(h.run("interactiveJob || publishedPage"), null);
  assert.equal(shown(h), "");
  assert.equal(h.el("find-more").hidden && h.el("candidate-prev").hidden, true);
  assert.match(h.notices.at(-1).text, /no longer active/);
  // The canvas is painted again, without the withdrawn suggestion's ghost.
  assert.equal(painted.at(-1), null);
  assert.equal(h.run("selectedCandidate"), null);
});

test("an Apply the engine refuses withdraws the suggestions; one that never arrived keeps them", async () => {
  const {h, calls} = engine();
  await h.run("startInteractiveSearch(null, null)");
  const apply = async index => {
    const row = h.run(`candidateRows[${index}]`);
    await row.show.click(); await row.apply.click();
  };
  // The request fails on its way: nothing is known about the suggestions.
  h.context.window.duplotrainApi = async () => { throw new Error("Failed to fetch"); };
  await apply(1);
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.run("interactiveJob.job_id"), "job-A");
  assert.match(h.notices.at(-1).text, /Failed to fetch/);
  // Another tab's new search has withdrawn them: the engine refuses the Apply, and
  // none of the cards shown can be applied any more.
  const painted = [];
  h.context.draw = () => painted.push(h.run("preview"));
  h.context.window.duplotrainApi = async path => {
    calls.push([path.replace("/api/", "")]);
    throw Object.assign(new Error("candidate is stale (solve again)"), {refused: true});
  };
  await apply(1);
  assert.equal(calls.at(-1)[0], "apply");
  assert.match(h.notices.at(-1).text, /candidate is stale/);
  assert.equal(h.run("interactiveJob || publishedPage"), null);
  assert.equal(shown(h), "");
  assert.equal(h.el("find-more").hidden && h.el("candidate-next").hidden, true);
  assert.equal(h.run("selectedCandidate"), null);
  assert.equal(painted.at(-1), null);
});

test("an Apply refused as stale shows the page of the state it adopted", async () => {
  const state = scene([], 7);
  state.search_job = told(7);
  const h = harness({state, events: true, omit: ["api"], overrides: {setTimeout: fn => { fn(); return 1; }}});
  h.run("redraw()");
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  // Another tab's Find more has published thirty-two on a new revision: the state
  // that comes with the refusal names them, and they are not withdrawn with it.
  h.context.window.duplotrainApi = async () => {
    throw Object.assign(new Error("The session changed in another tab."), {refused: true,
      code: "stale_revision", state: {...scene([], 8), search_job: told(8, 32)}});
  };
  const row = h.run("candidateRows[1]");
  await row.show.click(); await row.apply.click();
  assert.equal(h.context.S.revision, 8);
  assert.equal(h.run("publishedPages().found"), 32);
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 4");
  assert.match(h.notices.at(-1).text, /changed in another tab/);
});

test("a refused request for a published page withdraws the suggestions; one that never arrived keeps them", async () => {
  const {h} = engine();
  await h.run("startInteractiveSearch(null, null)");
  await h.run('startRouteAnalysis("all")');
  // The request fails on its way: it says nothing about the suggestions.
  h.context.window.duplotrainApi = async () => { throw new Error("Failed to fetch"); };
  await h.el("candidate-next").click();
  assert.equal(shown(h), "0,1,2,3,4,5,6,7");
  assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  assert.match(h.notices.at(-1).text, /Failed to fetch/);
  // The engine refuses it: another tab's new search has withdrawn them.
  h.context.window.duplotrainApi = async () => {
    throw Object.assign(new Error("This search is no longer active; start a new search"), {refused: true});
  };
  await h.el("candidate-next").click();
  assert.equal(h.el("candidate-next").hidden, true);
  assert.equal(shown(h), "");
  assert.match(h.notices.at(-1).text, /no longer active/);
});

for (const [name, run, hold, expected] of [
  ["the final publication", "startInteractiveSearch(null, null)", "/api/search/publish",
   [["search/publish", 0, "discovery"], ["search/page", 0, "pieces"]]],
  ["Check layout", "checkLayout()", "/api/check", [["check", undefined, undefined], ["search/page", 0, "pieces"]]],
  ["Test train", 'el("train-start").value = "[0,0]"; testTrain()', "/api/drive",
   [["drive", undefined, undefined], ["search/page", 0, "pieces"]]],
  ["a train analysis", 'startRouteAnalysis("all")', "/api/routes/tick",
   [["routes/start", undefined, undefined], ["routes/tick", undefined, undefined], ["search/page", 0, "pieces"]]],
]) {
  test(`a ranking chosen during ${name} is asked for once it is done`, async () => {
    const {h, calls, release} = engine(hold);
    if (hold !== "/api/search/publish") {
      await h.run("startInteractiveSearch(null, null)");
      await h.run("searchPageTo(1)");
    }
    const before = calls.length;
    const action = h.run(run);
    await turn();
    h.el("candidate-sort").value = "pieces"; h.el("candidate-sort").fire("change");
    release(); await action; await turn();
    const tail = calls.slice(before).map(c => c.slice(0, 3)).filter(c => c[0] !== "search/start" && c[0] !== "search/tick");
    assert.deepEqual(tail, expected);
    assert.equal(shown(h), "15,14,13,12,11,10,9,8");
    assert.equal(h.el("candidate-page").textContent, "Page 1 / 2");
  });
}

test("a ranking chosen while Find more is asked for starts its search on the first page", async () => {
  const {h, calls, release} = engine("/api/search/continue");
  await h.run("startInteractiveSearch(null, null)");
  await h.run("searchPageTo(1)");
  const before = calls.length;
  const more = h.run("continueSearch()");
  h.el("candidate-sort").value = "pieces"; h.el("candidate-sort").fire("change");
  release(); await more; await turn();
  assert.deepEqual(calls.slice(before).map(c => c.slice(0, 3)),
    [["search/continue", 1, "discovery"], ["search/tick", 0, "pieces"], ["search/publish", 0, "pieces"]]);
  assert.equal(shown(h), "15,14,13,12,11,10,9,8");
});

test("an unchanged ranking asks for nothing more after the publication or Check layout", async () => {
  const {h, calls} = engine();
  await h.run("startInteractiveSearch(null, null)");
  await h.run("checkLayout()");
  assert.deepEqual(calls.map(c => c[0]), ["search/start", "search/tick", "search/publish", "check"]);
});

test("a ranking changed and changed back during Check layout keeps the page shown", async () => {
  const {h, calls, release} = engine("/api/check");
  await h.run("startInteractiveSearch(null, null)");
  await h.run("searchPageTo(1)");
  const before = calls.length;
  const check = h.run("checkLayout()"); await turn();
  for (const sort of ["pieces", "discovery"]) { h.el("candidate-sort").value = sort; h.el("candidate-sort").fire("change"); }
  release(); await check; await turn();
  assert.deepEqual(calls.slice(before).map(c => c[0]), ["check"]);
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
  assert.equal(h.run("searchPage"), 1);  // Prev and Next step from the page shown
});

test("a ranking changed and changed back during Find more's final publication keeps the page shown", async () => {
  const {h, calls, release} = engine("/api/search/publish");
  const first = h.run("startInteractiveSearch(null, null)"); await turn(); release(); await first;
  await h.run("searchPageTo(1)");
  const before = calls.length;
  const more = h.run("continueSearch()"); await turn();
  for (const sort of ["pieces", "discovery"]) { h.el("candidate-sort").value = sort; h.el("candidate-sort").fire("change"); }
  release(); await more; await turn();
  assert.deepEqual(calls.slice(before).map(c => c.slice(0, 3)),
    [["search/continue", 1, "discovery"], ["search/tick", 1, "discovery"], ["search/publish", 1, "discovery"]]);
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
  assert.equal(h.run("searchPage"), 1);  // Prev and Next step from the page shown
});

test("a ranking changed and changed back during a refused edit keeps the page shown", async () => {
  // No follow-up asks for a ranking after an ordinary request: the page shown stays.
  const {h, release} = engine("/api/inventory", {refuse: true});
  await h.run("startInteractiveSearch(null, null)");
  await h.run("searchPageTo(1)");
  h.el("probe-count").value = "-1";
  const submit = h.run('submitInventory("straight", el("probe-count"), false)'); await turn();
  for (const sort of ["pieces", "discovery"]) { h.el("candidate-sort").value = sort; h.el("candidate-sort").fire("change"); }
  release(); await submit; await turn();
  assert.equal(h.el("candidate-page").textContent, "Page 2 / 2");
  assert.equal(h.run("searchPage"), 1);  // Prev and Next step from the page shown
});
