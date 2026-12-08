"use strict";
const run=()=>{
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function rank(masks){let cache=new Map();function go(c){if(cache.has(c))return cache.get(c);let b=0;for(let m of masks)if((c|m)!==c)b=Math.max(b,1+go(c|m));cache.set(c,b);return b;}return[go(0),cache.size];}
let families=0,positive=0,equalities=0,dualCases=0,states=0;
for(let n=2;n<=5;n++){
 const cols=Array.from({length:1<<n},(_,x)=>x).filter(x=>pop(x)>=2),F=[];
 function visit(k){
  if(k<cols.length){
   visit(k+1);if(F.every(z=>pop(z&cols[k])<=1)){F.push(cols[k]);visit(k+1);F.pop();}return;
  }
  families++;if(!F.length)return;positive++;
  let A=Array(n).fill(0);for(let j=0;j<F.length;j++)for(let i=0;i<n;i++)if(F[j]&(1<<i))A[i]|=1<<j;
  let [r,used]=rank(A);states+=used;let cap=r*(r+1)/2;
  if(F.length>cap)throw Error("bound");
  let active=A.filter(Boolean).length,allPairs=r===1&&F.length===1||F.every(x=>pop(x)===2)&&F.length===active*(active-1)/2;
  if((F.length===cap)!==allPairs)throw Error("equality");
  if(allPairs)equalities++;
  if(A.every(x=>pop(x)>=2)){
   let [s,more]=rank(F);states+=more;dualCases++;
   if(r!==s||n>cap||n+F.length>r*(r+1))throw Error("dual bound");
  }
 }
 visit(0);
}
return {families,positive,equalities,dualCases,states};
};
console.log(JSON.stringify(run()));
