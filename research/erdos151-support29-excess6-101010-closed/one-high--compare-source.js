'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const p=' const limit=require(\'node:process\').env.ONLY_KEY;\n if(limit&&limit!==g.map(o=>rpLines[RP.indexOf(o)]).join(\'|\')+\';\'+q+\';\'+r.join(\',\')+\';\'+ls.join(\',\')+\';cyc\'+r.cycles.join(\',\')+\';s\'+chosenS)return;\n';
const a=fs.readFileSync('control-full.js','utf8'),b=fs.readFileSync('control-filtered.js','utf8');
const m=b.indexOf(p);assert(m>=0);assert.equal(b.indexOf(p,m+p.length),-1);
assert.equal(b.slice(0,m)+b.slice(m+p.length),a);
console.log('PASS exact sole optional source difference');
