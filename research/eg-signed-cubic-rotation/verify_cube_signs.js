"use strict";
const assert=require("node:assert/strict");
const V=8, verts=Array.from({length:V},(_,i)=>i), masks=[1,2,4];
const edgeKey=(u,v)=>[u,v].sort((a,b)=>a-b).join(",");
const edgeKeys=[...new Set(verts.flatMap(u=>masks.map(k=>edgeKey(u,u^k))))];
const idx=new Map(edgeKeys.map((x,i)=>[x,i]));
const flag=(v,k,s)=>6*v+2*k+s;
const decode=f=>[Math.floor(f/6),Math.floor(f/2)%3,f%2];
const xs=Array.from({length:48},(_,i)=>i);
const distribution={};
for(let mask=0;mask<2**edgeKeys.length;mask++){
  const x=f=>{
    const [v,k,s]=decode(f), w=v^masks[k], t=1&(mask>>idx.get(edgeKey(v,w)));
    return flag(w,k,1^(s^t));
  };
  const c=f=>{const [v,k,s]=decode(f); return flag(v,(k+(s?2:1))%3,1^s);};
  const p=f=>c(x(f));
  const inv=[];
  for(const f of xs) inv[p(f)]=f;
  assert.equal(inv.length,48);
  assert.equal(new Set(inv).size,48);
  for(const f of xs){
    assert.equal(x(x(f)),f);
    assert.equal(x(p(f)),inv[x(f)]);
    assert.notEqual(x(f),f);
    assert.notEqual(x(f),p(f));
    const [v,k]=decode(f), [w,l]=decode(p(f));
    assert.equal(v^masks[k],w);
    assert.notEqual(w^masks[l],v);
  }
  const id=[], cycles=[];
  for(const f of xs){
    if(id[f]!==undefined)continue;
    const c0=[];let y=f;
    do {assert.equal(id[y],undefined);id[y]=cycles.length;c0.push(y);y=p(y);}while(y!==f);
    cycles.push(c0);
  }
  for(const f of xs)assert.notEqual(id[f],id[x(f)]);
  const kept=cycles.filter((c0,i)=>i<id[x(c0[0])]);
  const multiplicities=Array(edgeKeys.length).fill(0);
  for(const f of kept.flat()){
    const [v,k]=decode(f); multiplicities[idx.get(edgeKey(v,v^masks[k]))]++;
  }
  assert.ok(multiplicities.every(n=>n===2));
  const chi=V-edgeKeys.length+kept.length;
  distribution[chi]=(distribution[chi]||0)+1;
}
assert.ok(Object.keys(distribution).some(chi=>Number(chi)%2!==0));
console.log(JSON.stringify(distribution));
