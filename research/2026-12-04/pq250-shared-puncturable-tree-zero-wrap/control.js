'use strict';
const assert = require('node:assert/strict');
const B = x => x.toString(2);
const xor = (a,b) => a^b;
const members = (x,n) => Array.from({length:n},(_,i)=>i).filter(i=>(x>>i)&1);
const put = (m,k) => m.set(k,(m.get(k)||0)+1);
const signature = x => JSON.stringify([...x.entries()].sort());
const intersection = (a,b) => a.filter(x=>b.includes(x));
function trees(mask, lo, hi, p='') {
  const full=((1<<(hi-lo))-1)<<lo;
  if (!(mask&full)) return [];
  if ((mask&full)===full) return [p];
  const m=(lo+hi)>>1;
  return [...trees(mask,lo,m,p+'0'), ...trees(mask,m,hi,p+'1')];
}
function path(i,n) {
  return n===1 ? '' : B(i).padStart(Math.log2(n),'0');
}
function exposed(frontier,i,n) {
  return frontier.some(p=>path(i,n).startsWith(p));
}
let frontiers=0, archives=0, conjunctions=0, histories=0;
for(const n of [1,2,4,8]) {
  const lim=1<<n;
  const family = Array.from({length:lim},(_,i)=>trees(i,0,n));
  for(let mask=0;mask<lim;mask++) {
    const F=family[mask];
    for(const p of F) {
      const xs=F.filter(q=>q.startsWith(p));
      assert.deepEqual(xs,[p]);
      const denoted=Array.from({length:n},(_,j)=>j).filter(j=>path(j,n).startsWith(p));
      assert(intersection(denoted,members(mask,n)).length===denoted.length);
      if(p) {
        const parent=p.slice(0,-1);
        assert(Array.from({length:n},(_,j)=>j).some(j=>path(j,n).startsWith(parent)&&!(mask>>j&1)));
      }
    }
    for(let j=0;j<n;j++) assert.equal(exposed(F,j,n),Boolean(mask>>j&1));
    frontiers++;
  }
  for(let a=0;a<lim;a++) for(let b=0;b<lim;b++) {
    for(let j=0;j<n;j++) {
      const newEligibility = !exposed([...family[a],...family[b]],j,n);
      const priorEligibility = !(exposed(family[a],j,n)||exposed(family[b],j,n));
      assert.equal(newEligibility,priorEligibility);
      assert.equal(newEligibility,!((a|b)>>j&1));
      for(const published of [false,true]) {
        const eligible=newEligibility && !published;
        assert.equal(eligible,!((a|b)>>j&1)&&!published);
        conjunctions++;
      }
    }
    archives++;
    // The second snapshot can be another receiver, or a continuation
    // of the first receiver only if it was obtained by further erasure.
    if((a&b)===b) {
      for(const x of family[b]) assert(family[a].some(y=>x.startsWith(y)));
      histories++;
    }
  }
}
let enrollment=0;
for(const q of [2,4,8]) for(let r=1;r<=4;r++) {
  const entries=new Map(), prechosen=new Map();
  for(let z=0;z<q**r;z++) {
    const X=Array.from({length:r},(_,i)=>Math.floor(z/q**i)%q);
    const S=X[0], W=X.slice(1).map(x=>xor(x,S));
    put(entries,JSON.stringify([S,W]));
    for(let i=0;i<r;i++) assert.equal(i===0?X[0]:xor(X[i],W[i-1]),S);
    for(let independent=0;independent<q;independent++) {
      const V=X.map(x=>xor(x,independent));
      put(prechosen,JSON.stringify([independent,V]));
      V.forEach((w,i)=>assert.equal(xor(w,X[i]),independent));
    }
    enrollment++;
  }
  assert(entries.size===q**r&&[...entries.values()].every(c=>c===1));
  assert(prechosen.size===q**(r+1)&&[...prechosen.values()].every(c=>c===1));
}
function adaptiveLaw(b, exposeViaOther) {
  // Abstract final path hybrid: public sibling keys and a target OTP
  // simulate only the one-target ideal laws, not actual cryptography.
  const result=new Map();
  for(const s of [0,1]) for(const x of [0,1]) for(const c of [0,1]) {
    const ciphertext=xor(s,b);
    const choosesAlternate=Boolean(ciphertext^x);
    const exposed=choosesAlternate && exposeViaOther;
    const snap=exposed?s:'opaque sibling';
    put(result,JSON.stringify([x,c,ciphertext,choosesAlternate,snap]));
  }
  return result;
}
assert.equal(signature(adaptiveLaw(0,false)),signature(adaptiveLaw(1,false)));
assert.notEqual(signature(adaptiveLaw(0,true)),signature(adaptiveLaw(1,true)));
for(const targetLength of [1,2,3,8]) {
  for(const score of [-1,0,1]) for(let target=0;target<targetLength;target++) {
    for(let invalid=0;invalid<=1;invalid++) {
      const sum=Array.from({length:targetLength},(_,guess)=>!invalid&&guess===target?score:0)
        .reduce((a,b)=>a+b,0);
      assert.equal(sum,invalid?0:score);
    }
  }
}
const native=8*1088, baseline=native+8*512*32, shared=native+7*32;
assert.equal(native,8704);
assert.equal(baseline,139776);
assert.equal(shared,8928);
assert.equal(baseline-shared,130848);
console.log('frontiers='+frontiers+' archive-pairs='+archives+' eligible-controls='+conjunctions+' monotone-histories='+histories);
console.log('public-enrollment-pad-assignments='+enrollment+' independently prechosen variant and exact private recovery pass');
console.log('adaptive opaque laws identical, alternate-live raw snapshot separates laws, fair-score guessing exact');
console.log('baseline='+baseline+' shared='+shared+' removed='+(baseline-shared)+' percent='+((baseline-shared)*100/baseline).toFixed(4));
