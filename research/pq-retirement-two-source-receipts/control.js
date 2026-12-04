"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let c=0;for(;x;x&=x-1)++c;return c};
function thresholds(n){
  const F=(1<<n)-1, S=Array.from({length:F+1},(_,i)=>i);
  return Array.from({length:n},(_,k)=>S.filter(s=>pc(s)===k+1));
}
function anti(n){
  const F=(1<<n)-1,out=[];
  function go(at,a){
    if(at>F){if(a.length)out.push(a);return;}
    go(at+1,a);
    if(a.every(x=>(x&at)!==x&&(x&at)!==at))go(at+1,[...a,at]);
  }
  go(1,[]);return out;
}
const accepted=(A,E,f)=>A.every(x=>pc(x&E)>f);
const auth=(A,M)=>A.some(x=>(x&M)===x);
let checks=0,bounded=0,live=0,structures=0;
for(let n=1;n<=4;++n) {
  const F=(1<<n)-1,S=Array.from({length:F+1},(_,i)=>i);
  for(const A of anti(n)){
    ++structures;
    const a0=Math.min(...A.map(pc));
    for(let f=0;f<=n;++f){
      const early=S.filter(u=>pc(u)<=f);
      for(const E of S){
        assert.equal(accepted(A,E,f),early.every(u=>!auth(A,u|(F^E))));++checks;
        for(let g=0;g<=n;++g){
          const late=S.filter(v=>(v&E)===0&&pc(v)<=g);
          const force=early.some(u=>late.some(v=>auth(A,u|v)));
          assert.equal(force,A.some(x=>pc(x&E)<=f&&pc(x)<=f+g));
          ++bounded;
        }
      }
      for(let t=0;t<=n;++t){
        assert.equal(S.filter(m=>pc(m)<=t).every(m=>accepted(A,F^m,f)),a0>=f+t+1);
        ++live;
      }
    }
  }
}
console.log("all nonempty antichains on ≤4 sources",structures,";",checks,"unbounded late capture and",bounded,"bounded-late cases;",live,"silent-location liveness checks");
let sizes=0;
for(let n=1;n<=8;++n)for(let k=1;k<=n;++k)for(let f=0;f<k;++f){
  const A=thresholds(n)[k-1],F=(1<<n)-1;
  const E=Array.from({length:F+1},(_,i)=>i).filter(x=>accepted(A,x,f));
  assert.equal(Math.min(...E.map(pc)),n-k+f+1);++sizes;
}
console.log("threshold cardinality cross-check",sizes,"uniform policies");

// Toy crash histories with two sources: close is irreversible, excludes
// also hidden scratch by model. An authenticated ack can only come later.
function run(f) {
  const start=[0,0,3,0,0], A=[3];
  const seen=new Set(), jobs=[start];
  function add(s){const k=s.join();if(!seen.has(k)){seen.add(k);jobs.push(s)}}
  seen.add(start.join());
  let receipts=0,replays=0,crashProof=0;
  for(let k=0;k<jobs.length;++k){
    const [closed,signed,awake,silent,pub]=jobs[k];
    assert.equal(signed&closed,signed);
    if(pub){
      assert(accepted(A,signed,f));++replays;
      assert(!auth(A,3^closed)||f!==0); // at least a genuine cut
      assert.equal(pub,1);
    }
    for(let j=0;j<2;++j) {
      const q=1<<j;
      if(awake&q){
        add([closed|q,signed,awake,silent,pub]);
        add([closed,signed,awake^q,silent,pub]); // crash now, after or before
        if(closed&q)add([closed,signed|q,awake,silent,pub]);
        if(!silent)add([closed,signed,awake^q,silent|q,pub]); // forever silent
      } else if(!(silent&q)) {
        add([closed,signed,awake|q,silent,pub]); // retry after crash
        if((closed&q)&&!(signed&q))++crashProof;
      }
    }
    if(!pub&&accepted(A,signed,f)){add([closed,signed,awake,silent,1]);++receipts;}
  }
  return [jobs.length,receipts,replays,crashProof];
}
console.log("two-source atomic-order toy f=0 and f=1",JSON.stringify(run(0)),JSON.stringify(run(1)),"(states/first publications/replayed receipts/unsigned durable effects)");
// Silence observed before deletion and after deletion before ack is identical.
const before={closed:0,receiptWire:[]}, after={closed:1,receiptWire:[]};
assert.deepEqual(before.receiptWire,after.receiptWire);
assert.notEqual(before.closed,after.closed);
assert(auth([3],3));assert(!auth([3],2)); // one truly unavailable source differs
// API-only fence in the toy: opaque stale image cannot read at latest
// fence, while raw acquisition of the old plaintext is explicitly out.
const old={tag:0,body:"opaque-A"};
const allowed=(a,img)=>a===img.tag;
assert(allowed(0,old));assert(!allowed(1,old));
assert(auth([3],1|2)); // retained raw plaintext and the other contribution
console.log("silent-trace and opaque-versus-raw controls passed");
