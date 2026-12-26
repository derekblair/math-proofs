'use strict';
const assert = require('node:assert/strict');
let seed=0x829d0113;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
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
function lower(A,t,f){
  let l=0,r=A.length;
  while(l<r){let m=(l+r)>>>1;if(f(A[m])<t)l=m+1;else r=m;}
  return l;
}
const ord=(a,b)=>a<b?-1:a>b?1:0;


let circuits=0, boundary=0;
for(let z=0;z<160;z++){
const n=3+rng(7), k=1+rng(n), d=Math.min(k,n>>>1), W=keyWeights(n,k), Q=id(n), m=1+rng(9);
const top=Array.from({length:m},()=>BigInt(rng(37)-18)), theta=BigInt(rng(55)-27);
const G=Array.from({length:m},()=>({a:W.map(w=>500n*w+BigInt(rng(61)-30)),t:BigInt(rng(5000)-1300)}));
const Y=id(d).sort((a,b)=>ord(dot(W,a),dot(W,b)));
const YG=G.map(g=>Y.map(y=>dot(g.a,y)));
for(const A of YG)for(let i=1;i<A.length;i++)assert(A[i]>A[i-1]);
let got=0;
for(const z0 of id(n-d).map(q=>q<<d)){
 const e=new Map();
 for(let j=0;j<m;j++){
  const x=lower(YG[j],G[j].t-dot(G[j].a,z0),v=>v);
  e.set(x,(e.get(x)||0n)+top[j]);boundary++;
 }
 let v=0n,old=0;
 for(const x of [...e.keys()].sort((a,b)=>a-b)){
  if(v>=theta)got+=x-old;
  old=x;v+=e.get(x);
 }
 if(v>=theta)got+=Y.length-old;
}
const want=Q.reduce((k,x)=>k+Number(G.reduce((u,g,j)=>u+top[j]*flag(dot(g.a,x),g.t),0n)>=theta),0);
assert.equal(got,want);circuits++;
}
console.log(JSON.stringify({circuits,boundary}));
