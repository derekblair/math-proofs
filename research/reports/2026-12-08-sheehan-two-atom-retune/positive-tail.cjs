"use strict";
const assert = require("node:assert/strict");
const data = require("./zero-load-coefficients.json");
const F = Array.from({length:14}, (_,i) => [31+2*i,33+2*i]).concat([[61,63]]);
const R = [33,37,41,45,49,53,57,61];
assert(F.every(edge => edge.some(x => R.includes(x))));
assert(R.every(x => F.some(edge => edge.includes(x) && edge.filter(y => R.includes(y)).length === 1)));
for (const parity of ["oddTarget","evenTarget"]) {
  const rows=data[parity].filter(([,h])=>h["0,11"]>0);
  assert.equal(rows.length,14);
  const C=rows.reduce((s,[,h])=>s*BigInt(h["0,11"]),1n);
  const C8=rows.reduce((s,[,h])=>s*Array.from({length:8},(_,i)=>i+8)
    .reduce((v,r)=>v+BigInt(h["0,"+r]??0),0n),1n);
  assert(C*3n**19n > 25n**15n*2n**4n);
  assert(C8*2n**38n > 25n**15n*3n**23n);
  console.log(parity,C.toString(),C8.toString());
}
assert(2n*23n**8n > 25n**8n);
assert(46n*14n**15n > 15n**15n);
console.log("minimal cover and exact tail inequalities PASS");
