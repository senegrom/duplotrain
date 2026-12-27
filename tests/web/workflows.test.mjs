// The workflows get no more rights than they need, and publish the very files that both browsers tested.
import assert from "node:assert/strict";
import { readdirSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { readText } from "../../scripts/common.mjs";

const ROOT = path.join(import.meta.dirname, "../.."), GITHUB = path.join(ROOT, ".github"), WORKFLOWS = path.join(GITHUB, "workflows");
const workflows = readdirSync(WORKFLOWS).map(name => [name, readText(path.join(WORKFLOWS, name))]);
const actions = readdirSync(path.join(GITHUB, "actions")).map(name => [name, readText(path.join(GITHUB, "actions", name, "action.yml"))]);
const app = Object.fromEntries(workflows)["app-check.yml"], ready = Object.fromEntries(workflows)["programs.yml"];

/** The jobs of a workflow by name: whatever stands between one name, two spaces in, and the next. */
const jobs = text => Object.fromEntries(text.split("jobs:\n")[1].split(/^  (?=[\w-]+:\n)/m).slice(1).map(job => [job.split(":")[0], job]));
const { page, engine, program, build, browser, deploy } = jobs(app);

/** What each `permissions:` grants, by its owner: a job, or "" for the workflow. A block is an object, a value on the
 *  same line stays text, and a key at any other depth is reported by its line, so that nothing hides from the test. */
function permissions(text) {
  const found = {}, lines = text.split("\n"), depth = line => line.length - line.trimStart().length;
  let section = "", job = "";
  lines.forEach((line, i) => {
    if (!line.trim() || line.trim().startsWith("#")) return;
    const [key, ...rest] = line.trim().split(":"), indent = depth(line);
    if (indent === 0) section = key;
    if (indent === 2 && section === "jobs") job = key;
    if (key.replace(/['"]/g, "") !== "permissions") return;
    const owner = indent === 0 ? "" : indent === 4 && section === "jobs" ? job : `line ${i + 1}`;
    assert(!(owner in found), `permissions repeated for ${owner}`);
    const clean = value => value.replace(/ #.*/, "").trim().replace(/^['"]|['"]$/g, "");
    found[owner] = clean(rest.join(":")) || {};
    if (typeof found[owner] === "string") return;
    for (const inner of lines.slice(i + 1)) {
      if (inner.trim() && depth(inner) <= indent) break;
      const [scope, level] = inner.trim().split(":");
      if (scope && !scope.startsWith("#")) found[owner][scope] = clean(level);
    }
  });
  return found;
}

test("tokens may only read, but for the two jobs that publish", () => {
  for (const [name, text] of workflows) {
    assert.match(name, /\.ya?ml$/);
    const { "": all, ...some } = permissions(text);
    assert.deepEqual(all, { contents: "read" }, name);
    if (name === "app-check.yml") assert.deepEqual(some, { deploy: { contents: "read", pages: "write", "id-token": "write" } });
    else if (name === "programs.yml") assert.deepEqual(some, { publish: { contents: "write" } });
    else for (const [owner, scopes] of Object.entries(some)) {
      assert.equal(typeof scopes, "object", `${name}: ${owner}`);
      assert(Object.values(scopes).every(level => ["read", "none"].includes(level)), `${name}: ${owner}`);
    }
    // These would run with the repository's rights for a stranger's pull request.
    assert(!/pull_request_target|workflow_run/.test(text), name);
  }
});

test("every action is one commit of it, and no checkout leaves its token behind", () => {
  for (const [name, text] of [...workflows, ...actions]) {
    const used = [...text.matchAll(/uses:\s*(\S+)/g)].map(match => match[1]).filter(action => !action.startsWith("./"));
    for (const action of used) assert.match(action, /^[\w.-]+\/[\w./-]+@[0-9a-f]{40}$/, name);
    assert.equal(text.split("persist-credentials: false").length, text.split("actions/checkout@").length, name);
  }
});

test("what is downloaded is compared with a digest before it is unpacked or run", () => {
  const lean = Object.fromEntries(workflows)["state-law-check.yml"], blood = Object.fromEntries(actions)["setup-blood"];
  assert(!lean.includes("elan/master/"));
  assert(lean.includes("set -euo pipefail") && lean.includes("--default-toolchain none"));
  for (const [text, check, use] of [[lean, "sha256sum --check --strict", "./elan-init"], [lean, "sha256sum --check --strict", "tar -xzf"],
    [blood, "sha256sum -c sum", '"$tar" -xf']]) assert(text.indexOf(check) > 0 && text.indexOf(check) < text.indexOf(use), use);
  assert.equal(blood.match(/sum=[0-9a-f]{64}\b/g).length, 3);
  for (const [name, text] of [...workflows, ...actions]) assert(!/\|\s*(?:ba)?sh(?:\s|$)/m.test(text), name);
});

test("the site is built once, both browsers test that very build, and it alone is published", () => {
  assert.equal(app.split("run: node scripts/build-site.mjs --pages").length, 2);
  assert(build.includes("run: node scripts/build-site.mjs --pages") && build.includes("artifact_id: ${{ steps.bundle.outputs.artifact_id }}"));
  const id = "artifact-ids: ${{ needs.build.outputs.artifact_id }}", digest = "EXPECTED_SHA256: ${{ needs.build.outputs.sha256 }}";
  for (const [job, folder, use] of [[browser, "tested-bundle", "tar --extract"], [deploy, "verified-bundle", "actions/deploy-pages@"]]) {
    const check = `echo "$EXPECTED_SHA256  ${folder}/artifact.tar" | sha256sum --check --strict`;
    assert(job.includes(id) && job.includes(digest) && job.includes(check));
    assert(job.indexOf(check) < job.indexOf(use), use);
  }
  assert(browser.includes("DUPLOTRAIN_STATIC_DIST: ${{ github.workspace }}/webapp/dist"));
});

test("the job that publishes waits for every other one and runs nothing of the repository", () => {
  const others = Object.keys(jobs(app)).filter(name => name !== "deploy");
  assert.deepEqual(deploy.match(/needs: \[(.*)\]/)[1].split(", ").sort(), others.sort());
  assert(deploy.includes("if: github.event_name != 'pull_request' && github.ref == 'refs/heads/main'"));
  assert(!deploy.includes("actions/checkout@") && !deploy.includes("uses: ./"));
  assert.equal(deploy.split("run:").length, 2);  // its one command compares the digest
});

test("the browser tests run in both browsers, against the program that this run built", () => {
  assert(browser.includes("browser: [chromium, webkit]") && browser.includes("npx playwright test --project=${{ matrix.browser }}"));
  // Without this WebKit would skip the offline tests, and nobody would notice.
  assert(browser.includes("DUPLOTRAIN_TEST_SYSTEM_CA: ${{ matrix.browser == 'webkit' && '1' || '0' }}"));
  for (const job of [program, browser]) assert(job.includes("name: program-for-the-browser-tests\n"));
  assert(browser.includes("DUPLOTRAIN: ${{ github.workspace }}/program/duplotrain\n"));
});

test("the page, both packages and the engine's bytes are checked, and the program is built for three systems", () => {
  assert(page.includes('run: node --test "tests/web/*.test.*js"\n'));
  assert(engine.includes("run: node scripts/build-engine.mjs") && engine.includes("run: git diff --exit-code"));
  assert.deepEqual([...program.matchAll(/\{system: ([\w-]+),/g)].map(match => match[1]), ["linux-x86_64", "windows-x86_64", "macos-arm64"]);
  for (const step of ["run: blood check\n", "run: blood test\n", 'run: node --test "tests/desktop/*.test.mjs"']) assert(program.includes(step), step);
  assert(!/if:.*\n\s*run:|run:.*\n\s*if:/.test(program));  // on every system
  assert(program.includes("solve --curve 12"));  // used, not only built
});

// ---- the ready-made programs ----

const { build: make, try: attempt, publish } = jobs(ready), systems = ["windows-x86_64", "linux-x86_64", "macos-arm64", "macos-x86_64"];
const machines = job => [...job.matchAll(/\{system: ([\w-]+), os: ([\w.-]+)/g)].map(match => match.slice(1));

test("a program is made for every system, and asked from outside on a machine that did not build it", () => {
  const built = machines(make), tried = machines(attempt);
  assert.deepEqual([built, tried].map(list => list.map(([system]) => system)), [systems, systems]);
  built.forEach(([, os], i) => assert.notEqual(os, tried[i][1]));
  assert(attempt.includes('node --test "tests/desktop/*.test.mjs"') && attempt.includes("needs: build\n"));
  // Nothing of the computer it runs on: no DLL that Windows may lack, no C library of a new Linux, no newest macOS.
  assert(make.includes("target: x86_64-unknown-linux-musl}") && make.includes("MACOSX_DEPLOYMENT_TARGET: '13.0'") && attempt.includes("vcruntime140.dll (exit 1)"));
  // Nor its processor: by itself Ubuntu would take a C library that wants AVX2. Nor calls that Intel Macs answer in the way of old times.
  assert(make.includes("export BLOOD_CPU=x86-64-v2") && make.includes("sed -i '/Architecture-Variants/d' /etc/apt/apt.conf.d/*") && attempt.includes("qemu-x86_64 -cpu Nehalem"));
  assert(make.includes("jmp _%s$INODE64") && make.includes('grep -Fx "$twice"'));
  const manifest = readText(path.join(ROOT, "desktop/package.blood"));
  assert(manifest.includes('windows: Link { libs: ["libvcruntime"] }') && !manifest.includes("macos:"));  // which the workflow adds for Intel Macs
});

test("whoever takes a program gets the licences of all that is compiled into it", () => {
  const others = ["LICENSE.txt", "LICENSE-blood-others.md", "LICENSE-unicode.txt", "LICENSE-musl.txt"], readme = readText(path.join(ROOT, "scripts/package-readme.txt"));
  assert(make.includes('cp engine/LICENSE-* desktop/LICENSE-* "$folder"\n') && make.includes('scripts/package-readme.txt > "$folder/README.txt"\n'));
  for (const name of others) assert(make.includes(`"$folder/${name}"`) && readme.includes(name), name);
  // No licence lies where that command does not look.
  const all = readdirSync(ROOT, { withFileTypes: true }).filter(entry => entry.isDirectory() && !/^\.|node_modules|theory/.test(entry.name))
    .flatMap(({ name }) => readdirSync(path.join(ROOT, name)).filter(file => /licen[cs]e/i.test(file)).map(file => `${name}/${file}`));
  assert(all.length >= 4);
  for (const file of all) {
    assert.match(file, /^(?:engine|desktop)\/LICENSE-/);
    assert(readme.includes(`\n  ${path.basename(file)} `), file);  // which says what each of them is about
  }
});

test("only a version tag publishes, after every trial, and the job that does so runs nothing of the repository", () => {
  assert.match(ready, /\n  push:\n    tags: \['v\*'\]\n  pull_request:/);
  assert(publish.includes("if: startsWith(github.ref, 'refs/tags/v')\n    needs: try\n"));
  assert(!publish.includes("actions/checkout@") && !publish.includes("uses: ./"));
  assert.equal(publish.split("run:").length, 2);
  assert(publish.includes("sha256sum duplotrain-* > SHA256SUMS.txt") && publish.includes(" --verify-tag ") && attempt.includes('"duplotrain, version ${GITHUB_REF_NAME#v}"'));
  // Nothing that was handed over is unpacked or started, and no name or text of the event stands in the script itself.
  assert(!/\b(?:tar|unzip|7z|chmod) |\.\/|\/duplotrain/.test(publish));
  assert.deepEqual([...publish.matchAll(/\$\{\{\s*(.*?)\s*\}\}/g)].map(match => match[1]), ["github.token"]);
});
