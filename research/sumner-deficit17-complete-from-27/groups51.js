// Usage from the pinned source directory:
// node sumner-deficit17-zero-host51-groups.js GROUPS.ndjson
"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const negRefine = require("./neg-refine.js");
const standard = fs.readFileSync("group-scout-refined.js", "utf8");
const modified = standard.replace("D=16,H=63", "D=10,H=51").replace("!==33", "!==27");
assert.notEqual(standard, modified);
assert.ok(modified.includes("D=10,H=51") && modified.includes("!==27"));
const m = { exports: {} };
new Function("module", "require", modified)(m, k => {
  assert.equal(k, "./neg-refine.js");
  return negRefine;
});
const scout = m.exports, leaf = { b: 1, l: 1, d: 0, pos: [] };
const decode = ([b, l, d, pos]) => ({ b, l, d, pos: pos.map(decode) });
function needsCheck(v) {
  return v.b - 1 - v.pos.reduce((s, u) => s + u.b, 0) >= 8 || v.pos.some(needsCheck);
}
const ledger = { groups: 0, comparisons: 0, weight: 0, widths: {}, shapes: {} };
for (const line of fs.readFileSync(process.argv[2], "utf8").trimEnd().split("\n")) {
  const row = JSON.parse(line);
  const forest = [leaf, ...row.p.map(decode)];
  if (!forest.some(needsCheck)) continue;
  const result = [3, 4, 5, 6].reduce((best, h) => best || scout.run(forest, h), null);
  assert.ok([4, 5].includes(result?.h));
  ledger.groups++;
  ledger.comparisons += result.models;
  ledger.weight += row.weight;
  ledger.widths[result.h] = (ledger.widths[result.h] || 0) + row.weight;
  ledger.shapes[row.k] = (ledger.shapes[row.k] || 0) + 1;
}
assert.equal(ledger.groups, 1044);
assert.equal(ledger.comparisons, 7556);
assert.equal(ledger.weight, 7856466);
console.log(JSON.stringify(ledger));
