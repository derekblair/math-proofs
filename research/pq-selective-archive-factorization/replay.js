"use strict";
const assert=require("node:assert/strict");
const bits=(mask,n)=>Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1);
const ar=[0,3,6,7];
assert.ok(ar.every(x=>ar.every(y=>ar.includes(x|y))));
let groupCases=0;
for(let k=0;k<4096;k++){
  const S=Array.from({length:4},(_,i)=>(k>>3*i)&7);
  for(let J=0;J<16;J++){
    const inds=bits(J,4);
    const exact=ar.every(H=>S.every(s=>Boolean(s&H))===inds.every(i=>Boolean(S[i]&H)));
    const implied=S.every(s=>inds.some(i=>ar.every(H=>!(S[i]&H)||Boolean(s&H))));
    assert.equal(exact,implied);
    groupCases++;
  }
}
const budget=[0,1,2], limits=[1,2,0];
assert.ok(budget.every(H=>limits.every(x=>Boolean(x&H))===limits.slice(0,2).every(x=>Boolean(x&H))));
assert.ok(limits.slice(0,2).every(x=>budget.some(H=>Boolean(x&H))));

let modeCases=0;
for(let u=0;u<256;u++){
  const columns=Array.from({length:4},(_,i)=>u>>2*i&3);
  const S=columns.map((v,j)=>Array.from({length:10},(_,i)=>i)
    .reduce((mask,i)=>mask|((i>>1)<=j&&(v>>(i&1)&1)?1<<i:0),0));
  const invisible=columns.reduce((m,v,j)=>m|(v===0?1<<j:0),0);
  const need=columns.reduce((m,v,j)=>m|(columns.slice(0,j).every(x=>(x&v)!==x)?1<<j:0),0);
  for(let J=0;J<16;J++){
    const inds=bits(J,4);
    // A serial retirement of one target erases bank j at cut j+1.
    const open=Array.from({length:5},(_,i)=>i).every(t=>
      (t===0)===inds.every(i=>t<=i));
    const exact=Array.from({length:1024},(_,i)=>i).every(H=>
      S.every(s=>Boolean(s&H))===inds.every(j=>Boolean(S[j]&H)));
    const rule=invisible?Boolean((J&1)&&(J&invisible)):(J&need)===need;
    assert.equal(exact&&open,rule);
    modeCases++;
  }
}
const n=12,M=(1<<n)-1, pop=new Uint8Array(M+1);
for(let i=1;i<=M;i++)pop[i]=pop[i>>1]+(i&1);
const C=Array.from({length:M+1},(_,i)=>M-i).filter(x=>pop[x]===6).slice(0,512);
const blockCost=new Int32Array(M+1).fill(-1);
let states=0, edges=0, blocks=0;
const sub=(a,b)=>(a&b)===a;
for(let B=1;B<=M;B++){
  if(pop[B]>4)continue;
  blocks++;
  const entries=bits(B,n), m=(1<<entries.length)-1, W=1<<entries.length;
  const Q=[...new Set(C.map(c=>entries.reduce((a,i,j)=>a|(c>>i&1?1<<j:0),0)))].filter(Boolean);
  const H=new Set([0]);
  for(let k of Q)for(let e of [...H])H.add(e|k);
  const V=[];
  for(let a of H)for(let b of H)if(b!==m&&sub(b,a))V.push([a,b]);
  const code=(a,b)=>a*W+b;
  const active=new Set(V.map(([a,b])=>code(a,b)));
  // Every live coordinate-bank slot has its one-slot descendant among feasible states.
  // If j=2 only, (m,m^u); if j=1 it also has same coordinate live at j=2.
  for(let i=0;i<entries.length;i++){
    const rem=m^(1<<i);
    assert.ok(active.has(code(m,rem)));
    assert.ok(active.has(code(rem,rem)));
  }
  let E=0;
  for(const [a,b] of V){
    const raw=new Set();
    for(const S of Q) {
      raw.add(code(a|S,b));
      raw.add(code(a|S,b|S));
    }
    raw.delete(code(a,b));
    const options=[...raw].map(k=>[k/W|0,k&(W-1)]);
    for(const [x,y] of options){
      if(y===m)continue;
      assert.ok(active.has(code(x,y)));
      if(!options.some(([p,q])=>(p!==x||q!==y)&&sub(p,x)&&sub(q,y)))E++;
    }
  }
  blockCost[B]=E-V.length+1;
  assert.ok(blockCost[B]>=0);
  states+=V.length; edges+=E;
}
assert.equal(blocks,793);
const INF=1e9;
let dp=Array.from({length:7},()=>new Int32Array(M+1).fill(INF));
dp[0][0]=0;
for(let k=1;k<=6;k++)for(let mask=1;mask<=M;mask++){
  if(pop[mask]<k)continue;
  const first=mask&-mask, tail=mask^first;
  for(let s=tail;;s=(s-1)&tail){
    const B=s|first;
    if(blockCost[B]>=0)dp[k][mask]=Math.min(dp[k][mask],blockCost[B]+dp[k-1][mask^B]);
    if(s===0)break;
  }
}
const words=dp.slice(3).map(f=>f[M]);
assert.deepEqual(words,[306,87,44,18]);
const totals=words.map(x=>2272+512*32+2*820*32+x*32);
assert.deepEqual(totals,[80928,73920,72544,71712]);
const prior=2272+512*32+31*820*32+86638*32;
assert.equal(prior,3604512);
console.log(JSON.stringify({groupCases,modeCases,blocks,states,edges,words,totals,prior}));
