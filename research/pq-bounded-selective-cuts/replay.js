"use strict";
const assert=require("node:assert/strict");
const range=n=>Array.from({length:n},(_,i)=>i);
const bits=(m,n)=>range(n).filter(i=>m>>i&1);
const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
const sub=(a,b)=>(a&b)===a;
function direct(V,q) {
 const jn=V.length,N=1<<jn,ds=new Int8Array(N).fill(127);ds[0]=0;
 for(let t=0;t<=jn;t++) for(let a=0;a<q;a++){
  const e=V.reduce((s,v,j)=>s|((j>=t&&(v>>a&1))?1<<j:0),0);
  const old=ds.slice();
  for(let h=0;h<N;h++)if(ds[h|e]>old[h]+1)ds[h|e]=old[h]+1;
 }
 return ds;
}
function formula(V,J,q,b) {
 for(const j of range(V.length))if(!(J>>j&1)){
  const W=bits(J,V.length).map(k=>k<j?V[k]&~V[j]:V[k]);
  for(let A=0;A<1<<q;A++)if(pop(A)<=b&&W.every(w=>w&A))return false;
 }
 return true;
}
let cases=0,mismatch=0,attainable=0;
for(let u=0;u<512;u++){
 const V=range(3).map(i=>u>>3*i&7),D=direct(V,3);
 for(let b=0;b<=3;b++)for(let J=0;J<8;J++){
  const equal=range(8).every(H=>D[H]>b||!sub(J,H)||H===7);
  assert.equal(equal,formula(V,J,3,b));
  cases++;mismatch+=!equal;attainable+=D[7]<=b;
 }
}
assert.deepEqual([cases,mismatch,attainable],[16384,8243,6792]);
const strict=[5,6,4], Ds=direct(strict,3);
assert.equal(Ds[7],1);
assert.equal(formula(strict,3,3,1),true);
assert.equal(formula(strict,3,3,2),false);
assert.equal(Ds[3],2);
for(let q=1;q<=6;q++)for(let b=0;b<=q;b++){
 const V=range(q).map(j=>1<<j);
 let optimum=q;
 for(let J=1;J<1<<q;J+=2)if(formula(V,J,q,b))optimum=Math.min(optimum,pop(J));
 assert.equal(optimum,Math.min(q,b+1));
}
const n=12,M=(1<<n)-1;
const C=range(M+1).map(j=>M-j).filter(x=>pop(x)===6).slice(0,512);
function fixture(r) {
 const cost=new Int32Array(M+1).fill(-1);
 let blocks=0, states=0,edges=0;
 for(let B=1;B<=M;B++){
  if(pop(B)>4)continue;
  blocks++;
  const I=bits(B,n), W=1<<I.length, full=W-1, Q=[...new Set(C.map(c=>I.reduce((s,i,j)=>s|((c>>i&1)<<j),0)))].filter(Boolean);
  const H=new Set([0]);
  for(const S of Q)for(const j of [...H])H.add(j|S);
  const V=[];
  function nest(x){
   if(x.length===r){if(x.at(-1)!==full)V.push(x);return;}
   for(const h of H)if(!x.length||sub(h,x.at(-1)))nest(x.concat(h));
  }
  nest([]);
  const code=a=>a.reduce((s,x)=>s*W+x,0);
  const feasible=new Set(V.map(code));
  for(let i=0;i<I.length;i++)for(let j=0;j<r;j++) {
    const live=range(r).map(k=>k<j?full:full^(1<<i));
    assert(feasible.has(code(live)));
  }
  let E=0;
  for(const a of V){
   const options=new Map();
   for(const S of Q)for(let j=1;j<=r;j++){
    const y=a.map((u,i)=>i<j?u|S:u);options.set(code(y),y);
   }
   options.delete(code(a));
   for(const [k,y] of options){
    if(y.at(-1)===full)continue;
    assert(feasible.has(k));
    if(![...options].some(([l,z])=>l!==k&&z.every((u,i)=>sub(u,y[i]))))E++;
   }
  }
  cost[B]=E-V.length+1;
  assert(cost[B]>=0);
  states+=V.length; edges+=E;
 }
 assert.equal(blocks,793);
 const dp=range(7).map(()=>new Int32Array(M+1).fill(1e9));dp[0][0]=0;
 for(let k=1;k<=6;k++)for(let v=1;v<=M;v++){
  if(pop(v)<k)continue;
  const i=v&-v,t=v^i;
  for(let s=t;;s=(s-1)&t){
   const b=s|i;if(cost[b]>=0)dp[k][v]=Math.min(dp[k][v],cost[b]+dp[k-1][v^b]);
   if(s===0)break;
  }
 }
 const words=dp.slice(3).map(row=>row[M]), totals=words.map(x=>18656+26240*r+32*x);
 return {r,blocks,states,edges,words,totals};
}
const two=fixture(2),three=fixture(3);
assert.deepEqual(two.words,[306,87,44,18]);
assert.deepEqual(three.words,[1170,266,132,48]);
assert.equal(three.totals[2]-two.totals[2],29056);
console.log(JSON.stringify({cases,mismatch,attainable,strict:{all:Ds[7],retainedOnly:Ds[3]},two,three}));
