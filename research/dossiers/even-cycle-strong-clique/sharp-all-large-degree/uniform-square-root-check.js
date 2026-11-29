"use strict";
const assert=require("node:assert/strict");
let arith=0,paths=0,alternations=0;
for(let r=800;r<=5500;r+=7){
 for(const K of [r*r,(r+1)*(r+1)-1]){
  const n=2*K+1,goal=Math.floor(r/400);
  for(let l=2;l<=Math.ceil(r/100)+2;l++){
   const q=n-l;if(l>=r/100){assert(l*(l-1)/2-6>=l*goal);continue;}
   const h=16*l,c=50*l,b=q-c,s=l>>1;
   assert(q-l-2*h-1>=4*Math.floor(q/16));
   assert(q-h-1>=goal);assert(b-1>=goal);
   assert(b>=4*c+s+10);assert(b>=2*c+4);assert(c<=n-3);
   assert(q-2.5*c*c-4*c>=K);
   assert(K>=l*goal);
   arith++;
  }
 }
}
for(let l=2;l<=20;l++){
 const s=l>>1,c=2*s+4,b=7*c+s+11,n=b+c,threshold=2*c+5;
 for(let forced=0;forced<=s+1;forced++)for(let eligible=forced;eligible<=c;eligible++){
  const one=(v,x)=>x<=((v<forced)?2:(v<eligible)?b-threshold: b-1);
  const start=0,end=b-1;
  if(forced>s){
   const used=new Set();
   for(let i=0;i<=s+1;i++){
    const left=i===0?0:i-1,right=Math.min(i,s);
    const x=Array.from({length:b},(_,j)=>j).find(x=>!used.has(x)&&!one(left,x)&&!one(right,x));
    assert.notEqual(x,undefined);used.add(x);
   }
   assert.equal(used.size,s+2);alternations++;continue;
  }
  const t=l%2?s:Math.max(s-1,forced);
  if(eligible<t)continue;
  const omit=2*t-l+2,used=new Set([start,end]),p=[start];
  const select=(v,light)=>{
   const x=Array.from({length:b},(_,j)=>j).find(x=>!used.has(x)&&one(v,x)===light);
   assert.notEqual(x,undefined);used.add(x);return x;
  };
  for(let v=0;v<c;v++)p.push(select(v,v>=t),b+v,select(v,v>=t));
  p.push(end);
  p.splice(1,0,...Array.from({length:b},(_,j)=>j).filter(x=>!used.has(x)).slice(omit));
  assert.equal(p.length,n-omit);assert.equal(new Set(p).size,p.length);
  let wt=0;
  for(let i=1;i<p.length;i++){
   const a=Math.min(p[i-1],p[i]),d=Math.max(p[i-1],p[i]);
   assert(a<b);wt+=(d<b||one(d-b,a))?1:2;
  }
  assert.equal(wt,n+l-3);paths++;
 }
}
console.log({arith,paths,alternations});
