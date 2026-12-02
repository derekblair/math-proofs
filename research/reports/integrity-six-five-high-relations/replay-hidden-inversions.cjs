'use strict';
const assert=require('node:assert/strict');

const Fib=[0,1];for(let a=2;a<=16;a++)Fib.push(Fib[a-1]+Fib[a-2]);
let radiusTests=0,posets=0,faces=0,hiddenStep=0,gaps=[0,0,0,0];
for(let n=2;n<=6;n++){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 for(let m=0;m<2**E.length;m++){
  const p=Array(n).fill(0);E.forEach(([i,j],k)=>{if(m>>k&1)p[j]|=1<<i;});
  if(p.some((s,i)=>p.some((t,j)=>(s>>j&1)&&(t&~s))))continue;
  posets++;
  const avail=Array.from({length:n-1},(_,k)=>!(p[k+1]>>k&1));
  const runs=[];for(let k=0;k<n-1;){if(!avail[k]){k++;continue;}let h=k;while(avail[h])h++;runs.push([k,h-k]);k=h;}
  const want=runs.reduce((v,[_,r])=>v*Fib[r+2],1);
  let H=0;const adj=Array(n-1).fill(0);
  function rec(mask,order){
   if(order.length===n){
    const R=Array(n);order.forEach((x,i)=>R[x]=i);
    for(let k=1;k<n;k++){
     assert(E.some(([x,y])=>y-x>=k&&R[x]>R[y]) === E.some(([x,y])=>y-x>=k&&y-x<2*k&&R[x]>R[y]));
     radiusTests++;
    }
    if(E.some(([x,y])=>y-x>=2&&R[x]>R[y]))return;
    H++;
    for(let i=0;i<n-1;i++){
     if(R[i]>R[i+1])adj[i]++;
     const x=order[i],y=order[i+1],a=Math.min(x,y),b=Math.max(x,y);
     if(b-a>1&&!(p[b]>>a&1)){
      assert(x<y&&b-a<=3);
      hiddenStep++;gaps[b-a]++;
     }
    }
    return;
   }
   for(let i=0;i<n;i++)if(!(mask>>i&1)&&!(p[i]&~mask))rec(mask|1<<i,order.concat(i));
  }rec(0,[]);
  assert(H===want);
  for(const [k,r] of runs)assert(adj[k]*Fib[r+2]===H*Fib[r]&&adj[k+r-1]*Fib[r+2]===H*Fib[r]);
  faces+=H;
 }
}
assert(gaps[2]&&gaps[3]);console.log({radiusTests,posets,faces,hiddenStep,gaps});
