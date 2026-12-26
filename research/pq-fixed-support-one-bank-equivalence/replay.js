"use strict";
const a=require("node:assert/strict");
const n=12,M=(1<<n)-1, pop=new Uint8Array(M+1);
for(let i=1;i<=M;i++)pop[i]=pop[i>>1]+(i&1);
const C=Array.from({length:M+1},(_,i)=>M-i).filter(x=>pop[x]===6).slice(0,512);
const liveByBank=(S,progress,r)=>Array.from({length:r},(_,j)=>M^S.reduce((z,x,i)=>z|(progress[i]>j?x:0),0));
let historyChecks=0;
// Deterministic complete-history controls on a small analogue of the fixed support rule.
const toy=[3,5,6,9,10,12]; let s=72849639;
function next(){s=(Math.imul(1664525,s)+1013904223)>>>0;return s>>>9;}
for(let trial=0;trial<4000;trial++){
  const r=1+next()%5,p=toy.map(()=>0),E=Array(r).fill(0);
  let L=liveByBank(toy,p,r);
  for(let j=0;j<12;j++){
    const i=next()%toy.length;
    if(p[i]<r)p[i]++;
    L=liveByBank(toy,p,r);
    if(next()&1)for(let j=0;j<r;j++)E[j]|=L[j];
  }
  a.ok(L.slice(1).every((l,j)=>(l&L[j])===L[j]));
  a.ok(E.slice(1).every((l,j)=>(l&E[j])===E[j]));
  for(const c of toy){
    a.equal(L.every(l=>Boolean(c&l)),Boolean(c&L[0]));
    a.equal(E.every(l=>Boolean(c&l)),Boolean(c&E[0]));
    historyChecks++;
  }
}
// Known fixed catalogue: object 0 can lose its full support without a direct retirement.
a.equal(C[0]&~(C[1]|C[7]),0);
a.ok(C[1]!==C[0]&&C[7]!==C[0]);

// Traverse state closure by queue instead of assuming support bits are independent.
const H=[0],seen=new Uint8Array(M+1);seen[0]=1;
for(let q=0;q<H.length;q++)for(const c of C){
  const v=H[q]|c;if(!seen[v]){seen[v]=1;H.push(v);}
}
a.equal(H.length,1698);
const cost=new Int32Array(M+1);
let liveStates=0,fullE=0;
for(let B=1;B<=M;B++){
  const S=[...new Set(C.map(c=>B&c))].filter(Boolean);
  const Q=[...new Set(H.map(u=>B&u))].filter(u=>u!==B);
  for (let bits=B;bits;bits&=bits-1) a.ok(Q.includes(B^(bits&-bits)), "missing canonical singleton remainder");
  let E=0;liveStates+=Q.length;
  for(const u of Q){
    const D=[...new Set(S.map(c=>c&~u))].filter(Boolean);
    // A cover is a nonempty inclusion-minimal increment. One comparison is on actual masks.
    E+=D.filter(d=>(u|d)!==B&&D.every(t=>t===d||(t&d)!==t)).length;
  }
  cost[B]=E-Q.length+1;
  a.ok(cost[B]>=0);
  if(B===M)fullE=E;
}
a.equal(liveStates,389790);a.equal(fullE,8482);
const INF=1e9,K=6;
const dp=Array.from({length:K+1},()=>new Int32Array(M+1).fill(INF));
const take=Array.from({length:K+1},()=>new Int32Array(M+1));
dp[0][0]=0;
for(let k=1;k<=K;k++)for(let mask=1;mask<=M;mask++){
  if(pop[mask]<k)continue;
  const first=mask&-mask, rest=mask^first;
  for(let sub=rest;;sub=(sub-1)&rest){
    const B=sub|first, z=cost[B]+dp[k-1][mask^B];
    if(z<dp[k][mask]){dp[k][mask]=z;take[k][mask]=B;}
    if(sub===0)break;
  }
}
const words=dp.slice(1).map(t=>t[M]);
a.deepEqual(words,[6786,173,31,9,3,0]);
// Independently recompute the exact baseline greedy support-intersection tree.
const nodes=C.map(v=>({v,h:0,n:1}));
while(nodes.length>1){
  let iBest=-1,jBest=-1,val=-Infinity;
  for(let i=0;i<nodes.length;i++)for(let j=0;j<i;j++){
    const A=nodes[i],B=nodes[j],h=Math.max(A.h,B.h)+1;
    if(h>12)continue;
    const z=1000000*pop[A.v&B.v]-10000*h-A.n-B.n;
    if(z>val){val=z;iBest=i;jBest=j;}
  }
  a.ok(iBest>=0);
  const A=nodes[iBest],B=nodes[jBest];
  nodes.splice(iBest,1);nodes.splice(jBest,1);
  nodes.push({v:A.v&B.v,h:Math.max(A.h,B.h)+1,n:A.n+B.n,k:[A,B]});
}
function refs(x,old=0){return pop[x.v&~old]+(x.k?.reduce((z,c)=>z+refs(c,x.v),0)??0);}
const r=refs(nodes[0]);a.equal(r,820);a.equal(nodes[0].h,11);
const setup=2272+32*C.length, fixed=setup+32*r;
const totals=words.map(x=>fixed+32*x);
a.deepEqual(totals,[262048,50432,45888,45184,44992,44896]);
const oldFive=2272+32*C.length+31*32*r+32*86638;
a.equal(oldFive,3604512);
a.equal(historyChecks,24000);
console.log(JSON.stringify({historyChecks,liveStates,greedyRows:r,depth:nodes[0].h,words,totals,oldFive}));
