'use strict';
const assert=require('node:assert/strict');
function counts(d) {
  const n=d.length, size=1<<n, full=size-1;
  const f=Array(size).fill(0n), g=Array(size).fill(0n);
  f[0]=1n; g[full]=1n;
  const next=(S,cb)=>{for(let v=0;v<n;v++)if(!(S>>v&1)&&!(d[v]&~S))cb(v,S|1<<v);};
  for(let S=0;S<full;S++) next(S,(v,T)=>f[T]+=f[S]);
  for(let S=full-1;S>=0;S--) next(S,(v,T)=>g[S]+=g[T]);
  const W=Array(3).fill(0n), win=Array(2).fill(0n);
  for(let S=0;S<full;S++) if (!(S&2) && !(d[1]&~S)) {
    const w=f[S]*g[S|2];
    W[(S&1)+((S>>2)&1)]+=w;
    if(!(S&1))win[0]+=w;
    if(!(S&4))win[1]+=w;
  }
  assert.equal(W.reduce((s,w)=>s+w,0n),f[full]);
  return {E:f[full],W,win};
}
let seeds=1, wins=0, cases=0, min=1;
function rng(m){seeds=(Math.imul(seeds,1664525)+1013904223)>>>0; return (seeds>>>8)%m;}
for(let n=3;n<=12;n++)for(let i=0;i<160;i++){
  const d=[0,0,0]; 
  for(let v=3;v<n;v++){let m=0;const density=1+rng(6);for(let u=0;u<v;u++)if(rng(9)<density)m|=1<<u; d.push(m||1<<rng(v));}
  for(let b=0;b<3;b++){
    const ix=[0,1,2];[ix[1],ix[b]]=[ix[b],ix[1]];
    const dd=d.map(m=>(m&~7)|ix.reduce((s,u,v)=>s|((m>>u&1)<<v),0));
    const {E,W,win}=counts(dd);
    cases++;
    if(win.every(w=>2n*w>=E)){wins++;assert(10000n*W[0]>2877n*E); min=Math.min(min,Number(W[0])/Number(E));}
  }
}
let analyticWinCases=0, exact=0;
for(let N=1;N<=3;N++)for(let k=0;k<=3;k++){
  const d=[0,0,0,...Array(k).fill(1),...Array(k).fill(4),...Array(N).fill(3),...Array(N).fill(6)];
  const {W}=counts(d);
  assert.equal(W[0]*BigInt(2*k+2*N+2),W[1]*BigInt(k+2*N+2));
  assert.equal(W[2]*BigInt(2*N+1),W[1]*BigInt(k+N+1));
  exact++;
}
for(let N=2;N<=1000;N++){
  // Pick the largest k that strictly satisfies the head-to-head condition.
  let k=0;
  while((k+1+2*N+2)*(2*N+1)>(k+1+N+1)*(2*(k+1)+2*N+2))k++;
  const A=BigInt(k+2*N+2), B=BigInt(2*k+2*N+2), C=BigInt(k+N+1), D=BigInt(2*N+1);
  assert(A*D>C*B); assert(10000n*A*D>2877n*(A*D+B*D+C*B));
  if(N===1000) {const Z=A*D+B*D+C*B; assert(308n*Z<1000n*A*D && 1000n*A*D<310n*Z);}
  analyticWinCases++;
}
console.log({cases,wins,min,exact,analyticWinCases});
