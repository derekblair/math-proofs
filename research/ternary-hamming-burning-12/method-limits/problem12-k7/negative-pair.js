"use strict";
const assert=require("node:assert/strict");
function run(k,p,check) {
  const n=3*k+1;
  const centers=p.flatMap((size,a)=>Array(size).fill(a));
  let dp=new Map([[0,1]]);
  const lo=[k,k-1,k-2], hi=[k+1,k+2,k+3];
  for(let j=1;j<=n;j++) {
    const out=new Map(),r=n-j,a=centers[j-1];
    const step=Array.from({length:3},(_,d)=>{
      const s=[d,(3+d-a)%3,(d+a)%3];
      return s.reduce((acc,t,idx)=>t===2?acc:acc+(1<<(5*(2*idx+t))),0);
    });
    for(const [id,weight] of dp)for(const inc of step) {
      const v=id+inc;
      let good=true;
      for(let z=0;z<3;z++){
        const x=(v>>(10*z))&31,y=(v>>(10*z+5))&31;
        const zz=j-x-y;
        for(const t of [x,y,zz]) if(t>hi[z]||t+r<lo[z])good=false;
      }
      if(good)out.set(v,(out.get(v)||0)+weight);
    }
    dp=out;
  }
  const total=[...dp.values()].reduce((a,b)=>a+b,0);
  assert(Number.isSafeInteger(total));
  assert.equal(total,check);
  console.log({k,n,profile:p,total});
}
run(6,[6,6,7],34587000);
run(7,[7,7,8],672966000);
