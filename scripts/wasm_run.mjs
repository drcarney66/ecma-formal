// wasm_run.mjs MODULE.mjs ARGS...: runs a wasm-emit program MODULE.mjs in a
// node Worker whose stack is STACK_MB, with ARGS as its arguments and direct
// node:fs access, and exits with its status. A trap (e.g. stack overflow) ends
// the instance: its message goes to stderr and the status is 134.
import { writeSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker, isMainThread, workerData } from "node:worker_threads";

const STACK_MB = 1024;

if (isMainThread) {
  const [modPath, ...args] = process.argv.slice(2);
  const worker = new Worker(new URL(import.meta.url), {
    workerData: resolve(modPath),
    argv: args,
    resourceLimits: { stackSizeMb: STACK_MB },
  });
  let trapped = false;
  worker.on("error", (e) => {
    trapped = true;
    writeSync(2, `${e instanceof Error ? `${e.name}: ${e.message}` : e}\n`);
  });
  worker.on("exit", (code) => {
    process.exitCode = trapped ? 134 : code;
  });
} else {
  const { default: create } = await import(pathToFileURL(workerData).href);
  const M = await create({ nodeRawFs: true });
  process.exitCode = M.callMain(process.argv.slice(2));
}
