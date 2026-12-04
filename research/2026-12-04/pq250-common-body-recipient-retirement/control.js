"use strict";
const assert=require("node:assert/strict");
function prefix(M,reveal) {
  const dist=new Map();
  for(let d=0;d<2;++d)for(let p0=0;p0<2;++p0)for(let p1=0;p1<2;++p1) {
    const C=d^M, rows=[d^p0,d^p1];
    const v=[C,...rows];
    if(reveal>=0) {
      const p=[p0,p1][reveal]; v.push(p);
      assert.equal(C^rows[reveal]^p,M);
    }
    const k=v.join();dist.set(k,(dist.get(k)||0)+1);
  }
  return [...dist].sort();
}
assert.deepEqual(prefix(0,-1),prefix(1,-1));
for(const reveal of [0,1]) {
  const a=new Set(prefix(0,reveal).map(x=>x[0]));
  assert(prefix(1,reveal).every(x=>!a.has(x[0])));
}
console.log("shared-body ideal law",prefix(0,-1).length,"equal opaque atoms; either recipient route separates all exposed atoms");
const commonOpen=1, ownAnnotation=0; // by design these concern distinct logical bodies
function annotation(m) {
  const f=new Map();
  for(let a=0;a<2;++a)for(let p=0;p<2;++p){
    const row=a^p, body=a^m;
    const k=[commonOpen,ownAnnotation,row,body].join();
    f.set(k,(f.get(k)||0)+1);
  }
  return [...f].sort();
}
assert.deepEqual(annotation(0),annotation(1));
console.log("separate recipient annotation law",annotation(0).length,"equal atoms given common/other annotation Open");
// Candidate snapshot choice depends on the public challenge; a fixed
// ideal independent route component supports another ordinary Open.
function adaptive(bit) {
  const out=new Map();
  for(let d=0;d<2;++d)for(let p=0;p<4;++p)for(let x=0;x<2;++x)for(let coin=0;coin<2;++coin) {
    const r0=p&1,r1=p>>1,C=d^bit, wraps=[d^r0,d^r1];
    // A branch that exposes either eligible route is invalid and
    // has an independent fair score, not a conditioned result.
    const invalid=(C^x)===1;
    const view=invalid?["fair",coin]:["accept",C,wraps,x];
    const k=JSON.stringify(view);out.set(k,(out.get(k)||0)+1);
  }
  return [...out].sort();
}
assert.deepEqual(adaptive(0),adaptive(1));
console.log("adaptive snapshot branch",adaptive(0).length,"identical scored toy transcript atoms");
// Out-of-primitive retirement/identity fixture: no output if stale,
// wrong role, unavailable typed route, or wrong exact manifest.
const seal={enr:2,body:19,which:1,bytes:"body"};
function open(s,p,d){
 return s==="current"&&p===1&&JSON.stringify(d)===JSON.stringify(seal);
}
assert(open("current",1,seal));assert(!open("retired",1,seal));
assert(!open("current",0,seal));assert(!open("current",1,{...seal,body:20}));
assert(!open("current",1,{...seal,enr:1}));assert(!open("current",1,{...seal,bytes:"changed"}));
console.log("retirement, alternate-scope, version, and altered-manifest toy decisions verified");
const n=8,m=512;
assert.equal(n*m*(1088+32),4587520);
assert.equal(n*1088+n*m*32,139776);
assert.equal((m-1)*n*1088,4447744);
console.log("matched capsule and row bytes 4587520 versus 139776, excluding equal bodies and authentication");
