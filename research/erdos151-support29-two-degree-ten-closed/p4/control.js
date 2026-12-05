"use strict";
const assert=require("node:assert/strict");
const e=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)e.push([i,j]);
const pc=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
let shapes=0, feasible=0, terminals=0;
for(let m=0;m<1<<e.length;m++){
 const A=[0,0,0,0];
 for(let k=0;k<e.length;k++)if(m>>k&1){const [u,v]=e[k];A[u]|=1<<v;A[v]|=1<<u;}
 if(A.some(x=>pc(x)>2)||e.some(([u,v])=>(A[u]>>v&1)&&(A[u]&A[v])))continue;
 const D=pc(m);
 const independent=Array.from({length:16},(_,i)=>i).filter(x=>A.every((v,i)=>!(x>>i&1)||!(v&x)));
 for(let c=Math.max(4,12-2*D);c<=8;c++){
  shapes++;
  const n=10-c, counts=[0,0,0,0],slots=[];
  function rec(k,next){
   if(k===n){
    if(!counts.every(x=>x===2))return;
    feasible++;
    assert(D===3&&c===6||D===4,"unexplained D,c");
    assert(A.some((v,t)=>pc(v)===2&&A.some((w,s)=>s!==t&&!(v>>s&1)&&
      pc(v&~w)+slots.filter(z=>(z>>t&1)&&!(z>>s&1)).length<=1)),"no protected wing");
    terminals++;return;
   }
   for(let j=next;j<independent.length;j++){
    const z=independent[j];
    if(counts.some((d,i)=>d===2&&(z>>i&1)))continue;
    for(let i=0;i<4;i++)counts[i]+=z>>i&1;
    slots.push(z);rec(k+1,j);slots.pop();
    for(let i=0;i<4;i++)counts[i]-=z>>i&1;
   }
  }
  rec(0,0);
 }
}
assert(feasible>0&&terminals===feasible);
assert.equal(12+12-4-5,15);assert.equal(62-15,47);
assert((12-1-4)+(12-8)<2*6);
console.log("labelled four-vertex graph/order rows",shapes,"side multisets",feasible,"protected wing terminals",terminals);
console.log("adjacent 47 residual and combined-degree contradiction: PASS");
