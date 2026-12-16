'use strict';
const {splitDecide}=require('../split-affine');
const divs=[[0,5],[1,4],[2,3]]; // indices 01,02,03,12,13,23, complementary
const mod=x=>(x%3+3)%3;
function build(states,omit,sign){
 // Reserve 45 slots only while constructing literal linear forms, then
 // compact to active slots. Gauge unit a=1,c=0 for star-away from color 0
 // is allowed even in the partial relaxation; no remaining b/u gauge.
 const slots=Array.from({length:36},()=>[]);
 const R=[],I=[];
 const unit=(j,k=1)=>[[j,k]];
 for(const [i,{p,q,L}] of states.entries()){
  if(divs[omit].includes(i)){
   continue;
  }
  const a=p===0?1:((sign&(1<<(i-3)))?-1:1);
  I.push(unit(36+i));
  for(const [t,zeros] of L.entries()){
   I.push(unit(3*i+t));
   for(const [k,z] of zeros.entries()){
    const x=[[3*i+t,k],[18+3*i+t,1]];
    const y=x.map(([j,c])=>[j,a*c]);y.push([36+i,t]);if(p!==0)y.push([42+i-3,1]);
    slots[4*z+p].push(x);slots[4*z+q].push(y);
   }
  }
 }
 for(const [k,L] of slots.entries()){
  if(L.length===3)R.push(L.flat());
  for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)
   I.push(L[i].concat(L[j].map(([u,v])=>[u,-v])));
 }
 const all=[...new Set(R.concat(I).flatMap(row=>row.map(([j])=>j)))].sort((a,b)=>a-b);
 const index=new Map(all.map((x,i)=>[x,i]));const n=all.length;
 function dense(row){const r=new Int8Array(n+1);for(const [j,v] of row){const k=index.get(j);r[k]=mod(r[k]+v);}return r;}
 return {R:R.map(dense),I:I.map(dense),varCount:n};
}
function survives(states,omit){
 const K=divs[omit].find(i=>i>=3), bit=1<<(K-3);
 let tests=0,nodes=0;
 for(let sign=0;sign<8;sign++)if(!(sign&bit)){
  const D=splitDecide(build(states,omit,sign));tests++; nodes+=D.nodes;
  if(D.sat)return {sat:true,tests,nodes};
 }
 return {sat:false,tests,nodes};
}
module.exports={build,survives,divs};
