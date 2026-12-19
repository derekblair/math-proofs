'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
const tableau={};
for(const f of [8,9,10]){
 const R=JSON.parse(fs.readFileSync(process.argv[2]+'/ATLAS-'+f+'.log'));
 tableau[f]=R.types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>4-2*(f-8)).map(t=>t.adj);
}
assert.deepEqual([8,9,10].map(f=>tableau[f].length),[7,53,567]);
const reduced={};
for(const f of [9,10])reduced[f]=tableau[f].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=13-f)));
assert.deepEqual([9,10].map(f=>reduced[f].length),[49,384]);
assert.deepEqual([9,10].map(f=>Math.max(...reduced[f].map(A=>A.filter(x=>pop(x)===4).length))),[3,5]);
const residues=reduced[9].filter(A=>A.filter(x=>pop(x)===4).length===3&&!A.some(x=>pop(x)===2)).map(A=>{
 const V=A.reduce((s,x,i)=>s|(pop(x)===4?1<<i:0),0);
 return pos(V).reduce((s,i)=>s+pop(A[i]&V),0)/2;
}).sort((a,b)=>a-b);
assert.deepEqual(residues,[0,1]);
let triple=0,fold=0,two=[],matching=0;
for(const A of tableau[8]){
 const d=A.map(pop),lo=pos(d.reduce((s,x,i)=>s|(x===2?1<<i:0),0));
 const hi=d.reduce((s,x,i)=>s|(x===4?1<<i:0),0);
 assert(lo.length%2===0);
 for(const i of lo)for(const j of lo)for(const k of lo)if(i<j&&j<k&&new Set([A[i],A[j],A[k]]).size===3&&pop(A[i]|A[j]|A[k])===3)triple++;
 if(lo.length===2&&!hi){
  const [i,j]=lo, u=A[i],v=A[j];
  assert.equal(A[i]>>j&1,0);assert.equal(u&v,0);
  for(const [X,Y] of [[u,v],[v,u]])
   for(const w of pos(X)){assert.equal(pop(A[w]&X),0);assert.equal(pop(A[w]&Y),1);}
  matching++;
 }
 if(lo.length===4&&hi){
  const v=lo.filter(i=>pop(A[i]&hi)!==2);
  assert.equal(v.length,2);assert.equal(A[v[0]]&A[v[1]],0);fold++;
 }
 if(lo.length===4&&!hi){
  assert(lo.every(i=>lo.filter(j=>A[i]>>j&1).length<=1));
  two.push(lo.reduce((s,i)=>s+lo.filter(j=>A[i]>>j&1).length,0)/2);
 }
}
assert.equal(triple,0);assert(fold>0);assert.deepEqual(two.sort(),[0,2]);
console.log("adjacent protected-wing gate: degree nine",reduced[9].length,"degree ten",reduced[10].length);
console.log("degree-nine three-high zero-low induced high-edge counts",JSON.stringify(residues));
console.log("ordinary triple low-neighborhood obstruction and four-low controls: PASS");
assert.equal(matching,1);
console.log("unique no-high two-low witness cross-matching: PASS");
