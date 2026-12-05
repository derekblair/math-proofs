"use strict";
const assert=require("node:assert/strict");
const cur=()=>({version:0,enabled:1,gen:0,mail:-1,opaque:0,attempts:[null,null],noise:0});
const copy=s=>JSON.parse(JSON.stringify(s));
const state=s=>JSON.stringify(s);
const seen=new Set(), Q=[];
function push(s){const k=state(s);if(!seen.has(k)){seen.add(k);Q.push(s);}}
function stage(s,i){
  if(s.opaque>>i&1)return null;
  const t=copy(s);t.opaque|=1<<i;t.attempts[i]={stage:1};return t;
}
function read(s,i){
  if(!s.attempts[i])return null;
  const t=copy(s);
  t.attempts[i]={stage:2,check:Boolean(s.enabled&&s.gen===0&&s.mail<0),v:s.version};
  return t;
}
function revokeOrRegrant(s){
  if(s.gen===2)return null;
  const t=copy(s);++t.gen;++t.version;t.enabled^=1;return t;
}
function unrelated(s){
  if(s.noise)return null;
  const t=copy(s);t.noise=1;++t.version;return t;
}
function commit(s,i){
  const p=s.attempts[i];
  if(!p||p.stage!==2||!p.check||p.v!==s.version)return null;
  const t=copy(s); ++t.version;t.mail=i;return t;
}
function crash(s,i){if(!s.attempts[i])return null;const t=copy(s);t.attempts[i]=null;return t;}
const dummy=2, pads=[1,3], bodies=pads.map(x=>x^dummy);
function reveal(s,who,i,body){
  if(who!==0||s.mail!==i||i<0||body!==bodies[i])return null;
  assert(s.opaque>>i&1);
  return body^pads[i];
}
push(cur());
let steps=0, wins=0, fails=0, retained=0, stale=0, bare=0;
for(let at=0;at<Q.length;++at){
  const s=Q[at];
  const n1=revokeOrRegrant(s),n2=unrelated(s);
  if(n1)push(n1);if(n2)push(n2);
  for(let i=0;i<2;++i) {
    for(const n of [stage(s,i),read(s,i),crash(s,i)])if(n)push(n);
    const n=commit(s,i);
    ++steps;
    if(n){
      assert(s.enabled&&s.gen===0&&s.mail<0);
      assert.equal(n.mail,i);
      assert.equal(reveal(n,0,i,bodies[i]),dummy);
      assert.equal(reveal(n,1,i,bodies[i]),null);
      assert.equal(reveal(n,0,i,bodies[i]^1),null);
      assert.equal(reveal(n,0,i^1,bodies[i^1]),null);
      const loss=crash(n,i);
      assert.equal(reveal(loss,0,i,bodies[i]),dummy);
      ++wins;push(n);
    } else {
      ++fails;
      if(s.attempts[i]?.check && s.attempts[i].v!==s.version && !s.enabled)++stale;
    }
    if(s.mail<0){
      assert.equal(reveal(s,0,i,bodies[i]),null);
      if(s.opaque>>i&1)++bare;
    }
    if(s.mail===i && !s.enabled){
      assert.equal(reveal(s,0,i,bodies[i]),dummy);
      ++retained;
    }
    if(s.mail>=0)assert.equal(commit(s,i),null);
  }
}
assert(wins>0&&stale>0&&retained>0&&bare>0);
console.log("durable reference-CAS model",Q.length,"states;",steps,"commit attempts,",wins,"wins,",fails,"failures,",stale,"conflicting stale checks");
console.log("opaque/delivery cases",bare,"body-only states;",retained,"post-revoke historical reads of earlier publications");

// A checksum-free ideal stand-in for a nonrollback, exact-current
// root anchor. Same generation is not enough for two staged forks.
const ready=read(read(stage(stage(cur(),0),1),0),1);
const fork0=commit(ready,0),fork1=commit(ready,1);
const authstate=s=>JSON.stringify([s.version,s.enabled,s.gen,s.mail,s.noise]);
const accept=(root,img)=>authstate(root)===authstate(img);
assert.equal(fork0.version,fork1.version);
assert(accept(fork0,fork0));assert(!accept(fork0,fork1));
assert(!accept(revokeOrRegrant(fork0),fork0));
assert.equal(reveal(fork0,0,0,bodies[0]),dummy);
console.log("same-depth alternate image and stale authentic root both rejected");

// Fresh pad algebra in a small symbolic word space: both staged
// masks are jointly uniform for every dummy result.
for(let w=0;w<8;++w){
  const hist=Array(64).fill(0);
  for(let x=0;x<8;++x)for(let y=0;y<8;++y)++hist[(w^x)*8+(w^y)];
  assert(hist.every(v=>v===1));
}
console.log("dummy pad trace 8 same joint distributions, 64 public pairs each");

// Detached independent D has the same local trace before emit
// whether G was quietly revoked since its last observation or not.
let detached=0;
for(let reads=1;reads<=10;++reads){
  const delivered=Array(reads).fill("enabled");
  const dEmit=seen=>seen.at(-1)==="enabled";
  assert(dEmit(delivered)); // live progress trace
  const Gnow="revoked";
  assert(dEmit(delivered)&&Gnow==="revoked");
  ++detached;
}
const receiveBeforeCrash=[false,true];
for(const shouldRetry of [false,true]){
  const counts=receiveBeforeCrash.map(had=>Number(had)+Number(shouldRetry));
  assert(counts.some(c=>c!==1));
}
console.log("detached-last-read countermodels",detached,"check counts; no physical once-only action without completion witness");
