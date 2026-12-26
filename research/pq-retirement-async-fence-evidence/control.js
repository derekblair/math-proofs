"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let z=0;for(;x;x&=x-1)++z;return z};
function anti(n) {
  const F=(1<<n)-1,out=[];
  function go(j,q){
    if(j>F){if(q.length)out.push(q);return;}
    go(j+1,q);
    if(q.every(x=>(x&j)!==x&&(x&j)!==j))go(j+1,[...q,j]);
  }
  go(1,[]);return out;
}
const auth=(A,m)=>A.some(x=>(x&m)===x);
const test=(A,F,I,D)=>auth(A,I)||!auth(A,F^D);
let tables=0,cases=0,witness=0,blind=0;
for(let n=1;n<=4;++n){
  const F=(1<<n)-1;
  for(const A of anti(n)){
    ++tables;
    for(let I=0;I<=F;++I)for(let D=0;D<=F;++D)if(!(I&D)){
      let safe=true;
      for(let past=0;past<=F;++past)if((past&I)===I&&!(past&D)&&!auth(A,past)){
        for(let fut=past;fut<=F;++fut)if((fut&past)===past&&!(fut&D)&&auth(A,fut)){
          ++witness;safe=false;
        }
      }
      assert.equal(test(A,F,I,D),safe);++cases;
    }
    for(let E=0;E<=F;++E)for(let f=0;f<=n;++f){
      let safe=true;
      for(let U=0;U<=F;++U)if(pc(U)<=f&&!auth(A,U)&&auth(A,U|(F^E)))safe=false;
      assert.equal(safe,A.every(x=>(x&E)===x||pc(x&E)>f));++blind;
    }
  }
}
console.log("exact independent evidence",tables,"access structures;",cases,"evidence pairs,",witness,"literal new-release pairs,",blind,"blind pending caps");
let thresh=0;
for(let n=1;n<=7;++n)for(let k=1;k<=n;++k)for(let E=0;E<1<<n;++E)
  for(let I=E;;I=(I-1)&E){
    const F=(1<<n)-1,x=pc(I),ell=n-pc(E);
    assert.equal(x>=k||x+ell<k,pc(I)>=k||pc(F^(E^I))<k);
    ++thresh;
    if(I===0)break;
  }
console.log("threshold ambiguity-band controls",thresh);
function runs(n,AUTH){
  const F=(1<<n)-1;
  const states=[[0,0,0,0,0,-1]], seen=new Set();
  function add(s){const k=s.join(",");if(!seen.has(k)){states.push(s);seen.add(k);}}
  seen.add(states[0].join(","));
  let receipts=0,post=0,waiting=0;
  for(let v=0;v<states.length;++v){
    const [s0,s1,fence,log0,log1,pub]=states[v];
    for(let j=0;j<n;++j) {
      const p=1<<j;
      if(fence&p)continue;
      for(let i=0;i<2;++i){
        const h=[s0,s1,fence,log0,log1,pub];
        if(!(h[i]&p)){
          const prev=h[i];h[i]|=p;
          if(pub!==-1){
            assert(auth(AUTH[i],prev)||!auth(AUTH[i],h[i]));
            ++post;
          }
          add(h);
        }
      }
      add([s0,s1,fence|p,log0|(s0&p),log1|(s1&p),pub]);
    }
    assert.equal(s0&fence,log0);assert.equal(s1&fence,log1);
    if(pub===-1){
      if(test(AUTH[0],F,log0,fence^log0)&&test(AUTH[1],F,log1,fence^log1)){
        const old=(auth(AUTH[0],s0)?1:0)|(auth(AUTH[1],s1)?2:0);
        add([s0,s1,fence,log0,log1,old]);++receipts;
      } else ++waiting;
    }
  }
  assert(receipts>0&&waiting>0);
  return [states.length,receipts,waiting,post];
}
console.log("asynchronous two-request interleavings",JSON.stringify(runs(3,[[3],[3,6]])),JSON.stringify(runs(3,[[3,5,6],[7]])));
const A=[3]; assert(test(A,3,0,1)); assert(!test(A,3,1,0));
assert(!auth(A,1));assert(auth(A,1|2));
assert(auth([3],3)); assert(!auth([7],3)); assert(auth([7],7));
console.log("two-gate pre-issued and late-body countermodels passed");
