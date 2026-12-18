// node zero-host55-groups.js path/to/extracted-stable-source
"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
assert.equal(process.argv.length, 3);
const src = path.resolve(process.argv[2]);
function pinned(name, sha) {
 const bytes = fs.readFileSync(path.join(src,name));
 assert.equal(createHash("sha256").update(bytes).digest("hex"), sha, name);
 return bytes.toString("utf8");
}
const standard = pinned("group-scout-refined.js","7adba9f532b53f41ba078a2c42ab3ec9e646aaf3bb2391773651043f33f8702b");
const caps = pinned("neg-refine.js","dbbbf4a89f132b4a8ff318465bdef041a830fc4a23e7593ee7eb80dfc96cfb90");
const roster = pinned("GROUPS.ndjson","904672f6d7676f0d9088ee4993b2c9bf9859574f4fb1eddc6539a6820e37dd46");
const negModule = { exports: {} };
new Function("module", caps)(negModule);
const negRefine = negModule.exports;
const modified = standard.replace("D=16,H=63", "D=12,H=55").replace("!==33", "!==29");
assert.notEqual(standard, modified);
assert.ok(modified.includes("D=12,H=55") && modified.includes("!==29"));
const m = { exports: {} };
new Function("module", "require", modified)(m, k => {
  assert.equal(k, "./neg-refine.js");
  return negRefine;
});
const scout = m.exports, leaf = { b: 1, l: 1, d: 0, pos: [] };
const decode = ([b, l, d, pos]) => ({ b, l, d, pos: pos.map(decode) });
const ledger = { groups: 0, comparisons: 0, weight: 0, widths: {}, shapes: {} };
for (const line of roster.trimEnd().split("\n")) {
  const row = JSON.parse(line);
  const forest = [leaf, ...row.p.map(decode)];
  // A mass-ten node below the first level cannot belong to a raw miss.
  const found = forest.some(v => v.b - 1 - v.pos.reduce((s, u) => s + u.b, 0) === 10);
  if (!found) continue;
  assert.ok(["15", "4+11"].includes(row.k));
  const result = [3, 4, 5, 6].reduce((best, h) => best || scout.run(forest, h), null);
  assert.equal(result?.h, 4);
  ledger.groups++;
  ledger.comparisons += result.models;
  ledger.weight += row.weight;
  ledger.widths[result.h] = (ledger.widths[result.h] || 0) + row.weight;
  ledger.shapes[row.k] = (ledger.shapes[row.k] || 0) + 1;
}
assert.equal(ledger.groups, 64);
assert.equal(ledger.comparisons, 256);
assert.equal(ledger.weight, 3194280);
console.log(JSON.stringify(ledger));
