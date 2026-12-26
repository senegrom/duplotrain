// Compile the track engine, engine/*.blood, to engine/duplotrain.wasm: node scripts/build-engine.mjs [--blood COMMAND]
// COMMAND starts the Blood compiler (default: $BLOOD, or `blood` from the PATH).
import { parseArgs } from "node:util";
import { buildEngine, WASM } from "./engine.mjs";

const { blood } = parseArgs({
  options: { blood: { type: "string", default: process.env.BLOOD || "blood" } },
}).values;
console.log(`${WASM} is ready: ${Math.round(buildEngine(blood) / 1000)} kB`);
