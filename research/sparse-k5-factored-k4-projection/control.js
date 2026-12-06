"use strict";
const assert=require("node:assert/strict");
let total=0, doub=0, nz=0, mixed=0, cancelled=0, state=72761;
function rng(){state=(Math.imul(state,1664525)+1013904223)>>>0;return ((state>>>21)%7)-3;}
const span=n=>Array.from({length:n},(_,i)=>i);
function basis(n){
  const l=Math.log2(n),out=[];
  for(const j of span(n*n)){
   let ones=0,R=[[0,0,1]];
   for(let b=0;b<l;b++){
    const t=(j>>(2*b))&3;
    if(t===3)ones++;
    const local=t===0?[[0,0,1]]:t===1?[[1,1,1]]:[[0,1,1],[1,0,t===2?1:-1]];
    R=R.flatMap(([a,d,s])=>local.map(([x,y,z])=>[a+(x<<b),d+(y<<b),s*z]));
   }
   assert.equal(new Set(R.map(r=>r[0])).size,R.length);
   assert.equal(new Set(R.map(r=>r[1])).size,R.length);
   if(8*ones>=3*l)out.push(R);
  }
  return out;
}
for(const n of [2,4,8,16])for(let pass=0;pass<(n===16?2:8);pass++){
 const V=span(n), bs=basis(n), [ac,ad,bc,bd,ij,kl]=span(6).map(()=>V.map(()=>V.map(rng)));
 const wa=V.map(rng), wb=V.map(rng), wc=V.map(rng), wd=V.map(rng);
 const f=(a,b,c,d)=>wa[a]*wb[b]*wc[c]*wd[d]*ij[a][b]*kl[c][d]*ac[a][c]*ad[a][d]*bc[b][c]*bd[b][d];
 const rows=bs.map(R=>{
  if(R.some(x=>x[2]===-1))mixed++;
  const left=V.map(c=>R.map(([a,b,s])=>s*wa[a]*wb[b]*ij[a][b]*ac[a][c]*bc[b][c]));
  const right=R.map(([a,b])=>V.map(d=>ad[a][d]*bd[b][d]));
  return V.map(c=>V.map(d=>{
   const v0=R.reduce((sum,[a,b,s])=>sum+s*f(a,b,c,d),0);
   const v1=left[c].reduce((sum,l,i)=>sum+l*right[i][d],0)*wc[c]*wd[d]*kl[c][d];
   assert.equal(v1+0,v0+0); total++;if(v1)nz++;
   if(!v1&&R.some(([a,b])=>f(a,b,c,d)))cancelled++;
   return v1;
  }));
 });
 for(const i of span(bs.length))for(const C of bs){
  const v0=bs[i].reduce((sum,[a,b,s])=>sum+C.reduce((sum,[c,d,t])=>sum+s*t*f(a,b,c,d),0),0);
  const v1=C.reduce((sum,[c,d,t])=>sum+t*rows[i][c][d],0);
  assert.equal(v1+0,v0+0); doub++;
 }
}
assert(total&&doub&&nz&&mixed&&cancelled);
console.log(JSON.stringify({singleProjectedEntries:total,doubleProjectedEntries:doub,nonzero:nz,negativeBasisRows:mixed,liveArithmeticCancellations:cancelled}));
