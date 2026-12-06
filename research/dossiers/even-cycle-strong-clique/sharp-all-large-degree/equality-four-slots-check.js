"use strict";
const assert = require("node:assert/strict");
for (let r = 1; r <= 1024; r++) {
  const l = [];
  if (r === 1) {
    for (let x = 0; x < 4; x++) l.push([0, x]);
  } else {
    for (let i = 0; i < 4; i++) {
      const x = 2 * Math.floor(i / 2);
      l.push([i % 2, x], [i % 2, x + 1]);
      for (let j = 2; j < r; j++) l.push([j, i]);
    }
  }
  assert.equal(l.length, 4 * r);
  assert.equal(new Set(l.map(String)).size, 4 * r);
  assert.equal(l.filter((x, i) => x[0] === l[(i+1)%l.length][0]).length, 4);
}
console.log("1,024 component counts passed: exactly four doubled edges.");
