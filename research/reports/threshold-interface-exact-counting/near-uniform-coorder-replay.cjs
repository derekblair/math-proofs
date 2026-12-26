'use strict';
const assert = require('node:assert/strict');
let seed=0x829d0113;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
const max=(a,b)=>a>b?a:b, abs=a=>a<0n?-a:a;
function signed(weights,k,visit,i=0,s=0){
  visit(s);
  if(k===0)return;
  for(let j=i;j<weights.length;j++){
    signed(weights,k-1,visit,j+1,s+weights[j]);
    signed(weights,k-1,visit,j+1,s-weights[j]);
  }
}
function keyWeights(n,k){
  const w=[];
  for(let i=0;i<n;i++){
    const forb=new Set();
    signed(w,k-1,s=>forb.add(Math.abs(s)));
    let z=1; while(forb.has(z))z++;
    w.push(z);
  }
  return w.map(BigInt);
}
function dot(w,x){return w.reduce((s,a,i)=>s+((x>>>i)&1?a:0n),0n);}
const id=(n)=>Array.from({length:2**n},(_,i)=>i);
const pop=(a)=>{let b=0; for(;a;a&=a-1)b++;return b;};
const flag=(s,t)=>s>=t?1n:0n;

const D=1n<<192n, ntest=64;
let coeff=0, pairs=0, fibers=0, evals=0;
for(let z=0; z<ntest; z++){
 const n=3+rng(5), k=1+rng(n), X=id(n), w=keyWeights(n,k);
 const r=w.reduce((a,b)=>a+b,0n), C=2n*D*(r+1n), v=w.map(a=>C+a);
 const a=Array.from({length:n},()=>BigInt(rng(2049)-1024)), t=BigInt(rng(2049)-1024);
 const W=a.reduce((p,q)=>p+abs(q),abs(t));const L=2n*W+1n;
 const lift=a.map((p,i)=>p+L*v[i]), P=X.map(x=>dot(v,x)), A=X.map(x=>dot(lift,x));
 const check=q=>{assert(D*abs(q-L*C)<=L*C);coeff++;};
 lift.forEach(check); v.forEach(q=>check(L*q));
 const S=new Set();
 for(let j=0;j<=n;j++)for(let s=0n;s<=r;s++)S.add(C*BigInt(j)+s);
 assert.equal(S.size,(n+1)*(1+Number(r)));
 for(const x of X){assert(S.has(P[x]));for(let y=x+1;y<X.length;y++)if(pop(x^y)<=k){
   assert(P[x]!==P[y]);assert.equal(A[x]<A[y],P[x]<P[y]);pairs++;
 }}
 let total=0n;
 for(const s of S){
   fibers++;
   for(const x of X){
     const g=flag(A[x],t+L*s);
     const j=flag(g+8n*flag(P[x],s)-8n*flag(P[x],s+1n),9n);
     const h=s===P[x]?flag(dot(a,x),t):0n;
     assert.equal(j,h);total+=j;evals++;
   }
 }
 assert.equal(total,X.reduce((v,x)=>v+flag(dot(a,x),t),0n));
}
console.log(JSON.stringify({ntest,coeff,pairs,fibers,evals}));
