"use strict";
const assert=require("node:assert/strict");
const expected={
1:[3],
2:[177,21,3],
3:[5139,1440,198,27,3],
4:[134037,52389,12789,2001,321,33,3],
5:[3400449,1600524,531624,122124,21024,3624,474,39,3]
};
for (const k of [1,2,3,4,5]) {
  const n=3*k+1, target=[k+1,k,k], best=Array(2*k+1).fill(0);
  for(let r=0;r<=n;r++)for(let s=0;s+r<=n;s++){
    const c=[...Array(r).fill(0),...Array(s).fill(1),...Array(n-r-s).fill(2)];
    let dp=new Map([[0,1]]);
    for(let j=0;j<n;j++) {
      const next=new Map();
      for(const [key,value] of dp){
        const x=key&31,y=(key>>5)&31;
        const first=[x,y,j-x-y];
        for(let d=0;d<3;d++){
          if(first[d]>=target[d])continue;
          const t=(d-c[j]+3)%3;
          const w=key+(d<2?1<<(5*d):0)+(t<2?1<<(10+5*t):0);
          next.set(w,(next.get(w)||0)+value);
        }
      }
      dp=next;
    }
    const score=Array(2*k+1).fill(0);
    for(const [key,v] of dp){
      const x=(key>>10)&31,y=(key>>15)&31;
      let end=Math.max(...[x,y,n-x-y].map(a=>Math.max(k+1-a,a-k)));
      for(let i=2;i<end;i++)score[i]+=3*v;
    }
    for(let i=2;i<=2*k;i++)best[i]=Math.max(best[i],score[i]);
  }
  assert.deepEqual(best.slice(2),expected[k]);
  let choose=(n,k)=>{let x=1;for(let i=1;i<=k;i++)x=x*(n-i+1)/i;return x};
  let mass=3*choose(n,k+1)*choose(2*k,k);
  let total=best.slice(2).reduce((a,b)=>a+b,0);
  assert(mass>total);
  console.log(JSON.stringify({k,n,individualMaxima:best.slice(2),mass,total,slack:mass-total}));
}
