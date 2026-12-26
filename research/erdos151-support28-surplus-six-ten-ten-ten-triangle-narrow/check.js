'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
for(let m=0;m<2;m++){
 const seen=new Set();
 for(const p of ['all-high-0-4.log','all-high-5-18.log']){
  const l=fs.readFileSync(p,'utf8');
  for(const r of l.matchAll(/^7 statuses 444 completion seed (\d) (\d+) (.*)$/gm))if(+r[1]===m){
   const k=+r[2],v=JSON.parse(r[3]);assert(!seen.has(k));seen.add(k);
   assert.equal(v.cap,0);assert.equal(v.complete,0);assert(v.n>0);assert(v.max<=28);
  }
 }
 assert.deepEqual([...seen].sort((a,b)=>a-b),Array.from({length:18},(_,i)=>i).filter(i=>i!==4));
}
const other=fs.readFileSync('other-status.log','utf8');
for(let m=0;m<2;m++){
 const S=[];
 for(const r of other.matchAll(/^triangle statuses (\d{3}) completion mode (\d) (.*)$/gm))if(+r[2]===m){
  S.push([...r[1]].sort().join(''));
  const v=JSON.parse(r[3]);assert.equal(v.cap,0);assert.equal(v.whole,0);assert(v.max<=28);
 }
 assert.deepEqual(S.sort(),['222','223','224','233','234','244','333','334','344']);
}
console.log('PASS both modes exclude nine other status words and 17 of the 18 all-high representatives; index 4 remains');
