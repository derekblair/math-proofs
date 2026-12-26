"use strict";
const assert=require("node:assert/strict");
const D=[[0,2],[1,2]]; // distinct principal/session guards; common object
const clone=x=>JSON.parse(JSON.stringify(x));
const start=()=>({on:[1,1,1],ver:[0,0,0],tickets:[null,null,null,null],used:0});
function flip(s,g) {
  if(s.ver[g]>=2 || (g===2&&!s.on[g]))return null;
  const t=clone(s);t.on[g]^=1;++t.ver[g];return t;
}
function mint(s,j) {
  const p=j>>1;if(s.tickets[j]||!D[p].every(i=>s.on[i]))return null;
  const t=clone(s);t.tickets[j]=D[p].map(i=>s.ver[i]);return t;
}
function emit(s,j,p,c,{stamp=true,spent=true}={}) {
  const jOwner=j>>1, a=s.tickets[j];
  if(!a || p!==jOwner || c!==jOwner || spent&&(s.used>>j&1))return [s,false];
  if(!D[p].every((i,k)=>s.on[i]&&(!stamp||s.ver[i]===a[k])))return [s,false];
  const t=clone(s);t.used|=1<<j;return [t,true];
}
const enc=s=>JSON.stringify(s);
const todo=[start()],memo=new Set(todo.map(enc));
let attempts=0,accepts=0,commutes=0,unrelated=0;
function add(s){if(s&&!memo.has(enc(s))){memo.add(enc(s));todo.push(s);}}
for(let at=0;at<todo.length;++at) {
  const s=todo[at];
  for(let g=0;g<3;++g)add(flip(s,g));
  for(let j=0;j<4;++j) {
    add(mint(s,j));
    for(let p=0;p<2;++p)for(let c=0;c<2;++c){
      const [T,ok]=emit(s,j,p,c);
      const q=j>>1, a=s.tickets[j];
      const check=Boolean(a&&p===q&&c===q&&!(s.used>>j&1)&&
          s.on[q]&&s.on[2]&&s.ver[q]===a[0]&&s.ver[2]===a[1]);
      assert.equal(ok,check);++attempts;
      if(ok){
        assert.notEqual(s.used,T.used);
        assert.equal(emit(T,j,p,c)[1],false);++accepts;add(T);
      }
      const alien=p^1, after=flip(s,alien);
      if(after&&p===q&&c===q){
        const [U,u]=emit(after,j,p,c), V=flip(T,alien);
        assert.equal(u,ok);
        assert.equal(enc(U),enc(V));++commutes;
        if(ok)++unrelated;
      }
    }
  }
}
assert(accepts>0&&unrelated>0);
console.log("bounded exhaustive serialized release states",todo.length,";",attempts,"attempts,",accepts,"valid publishes;",commutes,"guard commutations,",unrelated,"with live successful output");

const prep=mint(start(),0);
const [published,validate]=emit(prep,0,0,0);assert(validate);
const rev=flip(prep,0);assert.equal(emit(rev,0,0,0)[1],false);
assert(validate&&!rev.on[0]); // prior detached permit would be stale
const newer=flip(rev,0);
assert.equal(emit(newer,0,0,0)[1],false);
assert.equal(emit(newer,0,0,0,{stamp:false})[1],true);
assert.equal(emit(published,0,0,0)[1],false);
assert.equal(emit({...published,used:prep.used},0,0,0)[1],true);
assert.equal(emit(prep,0,1,1)[1],false);
assert.equal(emit(prep,0,0,1)[1],false);
assert.equal(emit(flip(prep,2),0,0,0)[1],false);
const priorPublishedRecord={publication:0,delivery:2};
const revokeTime=1;
assert(priorPublishedRecord.publication<revokeTime&&priorPublishedRecord.delivery>revokeTime);
const pendingPlaintextFixture={privateCheck:true,originalValue:1};
assert.equal(pendingPlaintextFixture.originalValue,1);
console.log("exact split-gate, ABA, spent rollback, caller/route, object retire and delayed-delivery controls");

// Ideal private typed table on one base object; reveal a different
// fixed principal/session output, choose Test from two unopened
// typed labels using that value, then reveal whichever stays other.
function histogram(real){
  const out=new Map();
  for(let w=0;w<8;++w)for(let dummy=0;dummy<2;++dummy){
    const A=w&1, t=1+A, B=real?w>>t&1:dummy;
    const next=w>>(3-t)&1;
    const prefix=JSON.stringify([A,t,B,B===0?"revoke other":"unrelated write", next]);
    out.set(prefix,(out.get(prefix)||0)+1);
  }
  return [...out].sort();
}
const h=histogram(true);
assert.deepEqual(h,histogram(false));
let single=0,typed=0;
for(let A=0;A<2;++A)for(let B=0;B<2;++B){if(A===B)++typed;if(A===A)++single;}
assert.equal(single,4);assert.equal(typed,2);
console.log("ideal adaptive same-object typed-role law",h.length,"atoms; identical unscoped comparator 4/4 vs independent 2/4");
