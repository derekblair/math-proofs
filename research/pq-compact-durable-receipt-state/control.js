"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let c=0;for(;x;x&=x-1)++c;return c};
function observation(mask,N,R){
  return Array.from({length:N+R},(_,i)=>(mask>>i&1)?
    (i<N?"historical-only":"revoked"):(i<N?"publish-once":"live"));
}
let cross=0, floors=0, paths=0, prep=0, pref=0;
for(let L=0;L<=7;++L)for(let N=0;N<=L;++N){
  const R=L-N, F=(1<<L)-1, masks=Array.from({length:F+1},(_,i)=>i);
  const allRights=masks.map(s=>observation(s,N,R).join(";"));
  for(let a=0;a<=F;++a)for(let b=a+1;b<=F;++b){
    assert.notEqual(allRights[a],allRights[b]);++cross;
  }
  function rec(s,seen){
    const k=pc(s);const depthTags=seen.filter(x=>pc(x)===k);
    assert(depthTags.includes(s));
    if(s===F){
      assert.equal(seen.length,1+L*(L+1)/2);
      assert.equal(seen[0],0);
      ++paths;return;
    }
    const rest=F^s;
    const J=[];for(let b=rest;b;b&=b-1)J.push(s|(b&-b));
    assert.equal(J.length,L-k);
    for(const x of J){assert.equal(pc(x),k+1);assert(!seen.includes(x));}
    for(const x of J)for(const v of seen){
      const future=observation(x,N,R), old=observation(v,N,R);
      assert(future.some((w,i)=>w!==old[i]&&(x>>i&1)&&!(v>>i&1)));
      ++prep;
    }
    for(const x of J)rec(x,[...seen,...J]);
    ++pref;
  }
  rec(0,[0]);++floors;
}
console.log("mixed spend/revoke exact roster",floors,"profiles;",paths,"serial paths,",prep,"later-candidate conflicts,",cross,"cross-branch conflicts");
// Exact indistinguishable omissions absent a trustworthy completeness witness.
const old={committedMap:{},directory:{}};
const absentAfterReceiptWasCommitted=JSON.stringify(old);
const honestBeforeAnyReceipt=JSON.stringify(old);
assert.equal(absentAfterReceiptWasCommitted,honestBeforeAnyReceipt);
for(const permit of [false,true]) {
  const safetyOnOmittedSpent=!permit, progressOnUnused=permit;
  assert(!(safetyOnOmittedSpent&&progressOnUnused));
}
const current={committedMap:{id:"winner"},directory:{}};
assert.notEqual(JSON.stringify(current),honestBeforeAnyReceipt);
console.log("authenticated receipt omission versus genuine unspent: equal view without anchored map");
// Symbolic one-CAS selected receipt. Pads are computed from one abstract
// table, never stored in the mutable checkpoint. Only exact winners redeem.
let accepted=0, rejected=0, recovered=0, alternatives=0;
for(let p0=0;p0<4;++p0)for(let p1=0;p1<4;++p1)for(let w=0;w<4;++w){
  const stage=[{who:"a",id:0,body:w^p0},{who:"a",id:1,body:w^p1}];
  const table=[p0,p1];
  for(const chosen of [-1,0,1]) {
    const freshSnapshot=JSON.stringify({depth:Number(chosen>=0),chosen});
    assert(!freshSnapshot.includes("pad"));
    for(const who of ["a","b"])for(let id=0;id<2;++id)for(let b=0;b<4;++b){
      const restored=JSON.parse(freshSnapshot);
      const body=stage[id];
      const u=(restored.chosen===id&&who===body.who&&b===body.body)?table[id]:null;
      if(u===null){++rejected;continue;}
      assert.equal(b^u,w);++accepted;++recovered;
      if(p0===p1)++alternatives;
    }
  }
}
assert.equal(accepted,recovered);assert(alternatives>0);
console.log("recomputable ideal unlock",accepted,"exact binding recoveries,",rejected,"rejections;",alternatives,"accepted with equal raw pad words but distinct IDs");
const canon=[];
for(let w=0;w<4;++w){
  const h=Array(16).fill(0);
  for(let u=0;u<4;++u)for(let v=0;v<4;++v)++h[(w^u)*4+(w^v)];
  canon.push(h);
}
assert(canon.every(h=>h.every(x=>x===1)));
console.log("fresh distinct labels",canon.length,"identical dormant-mask laws");

// For two independent 1-bit outputs, any exact recoverable perfectly
// opaque ideal placement needs four secret states per public view.
let good=0;
for(let a=0;a<4;++a)for(let b=0;b<4;++b)for(let c=0;c<4;++c)for(let d=0;d<4;++d)
  if(new Set([a,b,c,d]).size===4)++good;
assert.equal(good,24);
console.log("per-public-view ideal entropy control",good,"injective maps out of 256");
