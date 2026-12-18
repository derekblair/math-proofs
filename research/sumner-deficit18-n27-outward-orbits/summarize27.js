"use strict";
const fs=require('node:fs'),assert=require('node:assert/strict');
const A=process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,'utf8')));
assert.equal(A.reduce((a,b)=>a+b.count,0),4134);
let hist={},checks=0;
const keys=new Set();
for(const a of A) {
  assert.equal(a.open.length,0);assert.equal(a.count,a.pass);checks+=a.checks;
  for(const x of a.passes){assert.equal(x.h+x.L+x.R,51);assert.ok(!keys.has(x.key));keys.add(x.key);hist[x.h]=(hist[x.h]||0)+1;}
}
assert.equal(keys.size,4134);
console.log(JSON.stringify({target:51,count:4134,checks,hist}));
