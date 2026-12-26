"use strict";
const assert = require("node:assert/strict");
function ceilLog2(n) { let p=1,b=0; while(p<n){p*=2;b++;} return b; }
let total=0,minimum=Infinity,witness=null;
for(let a=46;a<=239;a++){
 let rows=0,upper=-1;
 for(let k of [a,a-1]){
  for(let r=Math.ceil(k/10);2*r<=k;r++){
   const c=k-2*r;
   for(let s=0;s<=c;s++){
    const x=c-s;
    const clamp=j=>Math.min(Math.floor(s/2),Math.max(0,j));
    const j=clamp(Math.floor((2*s-x)/4)), j1=clamp(j+1);
    const f=z=>z*(2*s-2*z-x);
    const fmax=Math.max(f(j),f(j1));
    for(let t=1;t<=r;t++){
     const y=r-t;
     let E=x*(s*(s+1)/2+t*t)+y*(2*s*t+t*(t+1))
            +s*x*(x-1)/2+(s+t)*y*(y-1)+2*t*x*y+x*y+2;
     if(k===a-1) E+=s*x+t*(x+2*y)+s+x+t*t+6+ceilLog2(s+1)+fmax;
     assert(Number.isSafeInteger(E));
     rows++; if(E>upper)upper=E;
    }
   }
  }
 }
 const m=a+2;
 const delta=[-3,-2,-1].find(j=>(m-j)%3===0);
 const l=(m-delta)/3, d=m-l, n=d*(d+1)/2;
 assert(l-n<=-2 && 2*m-1-d*l<=-2);
 const clean=l*n-d*d-l*l-1;
 assert(27*(clean+a+3)>=2*a**3);
 const margin=clean-upper-ceilLog2(rows);
 assert(margin>a+2);
 total+=rows;
 if(margin<minimum){minimum=margin;witness=[a,upper,rows,clean];}
}
console.log("finite high-defect rows",total);
console.log("minimum exact margin",minimum,"at",JSON.stringify(witness));
console.log("high-defect 46..239 strict rank-share PASS");