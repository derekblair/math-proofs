"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const I=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
function read(f){return JSON.parse(fs.readFileSync("SIEVE-"+f+".log","utf8")).types;}
const charts8=read(8);assert.equal(charts8.length,7);
for(const {adj} of charts8){
 const d=adj.map(pop),hl=d.flatMap((x,i)=>x===4?[i]:[]),totalLow=d.filter(x=>x===2).length;
 assert(hl.length===0||hl.length===2);
 assert(totalLow>=hl.length);
 for(const a of hl){
  assert(hl.every(b=>!(adj[a]>>b&1)));
  const L=d.filter((x,b)=>x===2&&(adj[a]>>b&1)).length;
  assert(L>=2);if(L===4)assert.equal(totalLow,6);
 }
}
const ordinary=read(8).filter(t=>t.maxThreshold==="inf"||t.maxThreshold>12).map(t=>t.adj);
assert.equal(ordinary.length,4);
assert(ordinary.every(L=>L.every(a=>pop(a)<4)));
const special=read(10).filter(t=>t.maxThreshold>8&&t.adj.filter(a=>pop(a)===4).length===3);
assert.equal(special.length,1);
const T=special[0].adj,hs=T.reduce((m,a,i)=>pop(a)===4?m|1<<i:m,0), ordinarySlots=I(10).filter(i=>!(hs>>i&1));
const hSlots=ordinarySlots.map(i=>pop(T[i]&hs)).sort((a,b)=>a-b);
assert.deepEqual(hSlots,[1,1,1,2,2,2,3]);
assert.deepEqual(ordinarySlots.filter(i=>pop(T[i])===2).map(i=>pop(T[i]&hs)),[1]);
const allowed=new Map();
for(const L of ordinary)for(let a=1;a<256;a++)if(pop(a)<=3){
 const U=I(8).filter(i=>a>>i&1);
 if(U.some(i=>L[i]&a))continue;
 for(let b=1;b<256;b++)if(!(a&b)&&pop(b)<=3){
  const V=I(8).filter(i=>b>>i&1);
  if(V.some(i=>L[i]&b)||U.some(i=>(L[i]&b)!==b))continue;
  if(V.length>=2&&U.some(i=>pop(L[i])===2)||U.length>=2&&V.some(i=>pop(L[i])===2))continue;
  const key=U.length+":"+V.length;allowed.set(key,(allowed.get(key)??0)+1);
 }
}
assert.deepEqual([...allowed.keys()].sort(),["1:1","1:2","1:3","2:1","2:2","3:1"]);
assert.equal((3*3)%2,1); // q=2 slot ledger implies 2 n(2,2) = 3 centers times 3 slots.
console.log(JSON.stringify({hSlots,special:T,ordinaryTypes:ordinary.length,allowed:Object.fromEntries([...allowed].sort()),contradiction:"2*n(2,2)=9"}));
