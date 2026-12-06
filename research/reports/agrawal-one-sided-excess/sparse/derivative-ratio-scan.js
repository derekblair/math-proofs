"use strict";
const ns = Array.from({length:100},(_,i)=>i+1).concat([128,200,256,512,1024,2048]);
const rates = Array.from({length:26},(_,i)=>Math.exp(-i/4));
const ps = [.5,...Array.from({length:91},(_,i)=>1/(1+Math.exp(-(-13+i*26/90))))];
const lf=[0];
for (let i=1;i<=2048;i++) lf.push(lf[i-1]+Math.log(i));
let best={ratio:0};
let controls=0;
for(const n of ns){
  const mass=Array.from({length:n+1},(_,k)=>{
    const f=n-k;
    return Math.exp(lf[n]-lf[k]-lf[f]+(k?k*Math.log(k/n):0)+(f?f*Math.log(f/n):0));
  });
  for(const p of ps){
    const D=[];
    const start=Math.floor(n*p)+1;
    for(let k=start;k<=n;k++){
      const l=n-k;
      D[k]=(k?k*Math.log(k/(n*p)):0)+(l?l*Math.log(l/(n*(1-p))):0);
    }
    for(const a of rates){
      let sum=0;
      for(let k=start;k<=n;k++) sum+=mass[k]*D[k]*Math.exp(-a*D[k]);
      const ratio=2*a**1.5*sum;
      if(ratio>best.ratio) best={ratio,n,p,a};
      controls++;
    }
  }
}
console.log(JSON.stringify({controls,best}));
