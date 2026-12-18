// Recheck the original zero-excess source capsule's exact literal roster on a smaller host.
// CLI: node sumner-deficit17-zero-finite-literals.js literal63.js LITERALS.ndjson 30
"use strict";
const fs = require("node:fs");
const [solverPath, rosterPath, orderText] = process.argv.slice(2);
const order = Number(orderText);
if (![28, 29, 30, 31, 32].includes(order)) throw Error("Order 28–32 required");
const {createHash}=require("node:crypto");
function pinned(file,sha) {
 const bytes=fs.readFileSync(file);
 if(createHash("sha256").update(bytes).digest("hex")!==sha)throw Error("Unexpected archive SHA");
 return bytes.toString("utf8");
}
const source = pinned(solverPath,"2d0911e1da0c8560643d225848e1e3e042676deea085e6cade0e7ecb0c263399");
const roster = pinned(rosterPath,"5fd4cbcf0874cbd5c25e313d24a5a3c18f17e759247b70351933cd25e18c55cc");
const sentinel = '\nconst fs=require("fs");';
if (!source.includes(sentinel)) throw Error("Wrong pinned literal solver");
const solver = new Function(source.split(sentinel)[0] + "\nreturn adaptive;")();
const expected = { "15": 9324, "4+11": 2697, "5+10": 285, "6+9": 230 };
const actual = {}, stats = {}, original = new Set(), reduced = new Set();
const widths = [3, 4, 5, 6, 7], models = solver.modelSets(widths.at(-1));
const host = 2 * order - 3, remove = 33 - order;
function word(A, v = 0, p = -1) {
  return "(" + A[v].filter(([w]) => w !== p).map(([w, dir]) => (dir > 0 ? "+" : "-") + word(A, w, v)).sort().join("") + ")";
}
const open = [];
for (const line of roster.trim().split(/\r?\n/)) {
  const row = JSON.parse(line), A = row.A;
  if (A.length !== 33 || word(A) !== row.key || original.has(row.key)) throw Error("Invalid stable literal");
  original.add(row.key);
  actual[row.k] = (actual[row.k] || 0) + 1;
  if (order>28 && !["15", "4+11"].includes(row.k) && !(order === 29 && row.k === "5+10")) continue;
  const leaves = A[0].filter(([v, dir]) => dir === -1 && A[v].length === 1).map(([v]) => v);
  if (leaves.length !== 16) throw Error("Wrong hub leaves");
  const drop = new Set(leaves.slice(0, remove));
  const V = A.flatMap((_, v) => drop.has(v) ? [] : [v]);
  const lookup = new Map(V.map((v, i) => [v, i]));
  const B = V.map(v => A[v].flatMap(([w, dir]) => drop.has(w) ? [] : [[lookup.get(w), dir]]));
  if (B.length !== order || B[0].filter(([, dir]) => dir === -1).length !== order - 17) throw Error("Wrong finite order");
  const key = word(B);
  if (reduced.has(key)) throw Error("Repeated finite literal");
  reduced.add(key);
  const result = solver.task({ A: B, key }, models, widths, host);
  const bucket = stats[row.k] ??= { count: 0, comparisons: 0, widths: {} };
  bucket.count++;
  if (!result.h) { open.push({ A: B, key, k: row.k }); continue; }
  bucket.comparisons += result.checked;
  bucket.widths[result.h] = (bucket.widths[result.h] || 0) + 1;
}
if (original.size !== 12536 || Object.entries(expected).some(([key, n]) => actual[key] !== n)) throw Error("Incomplete stable roster");
console.log(JSON.stringify({ order, host, actual, stats, open }));
if (open.length) process.exitCode = 1;
