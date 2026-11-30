"use strict";

function multiset(types,j){
 let total=1n;
 for(let i=1;i<=j;i++)total=total*(types+BigInt(i)-1n)/BigInt(i);
 return total;
}
function product(exponents,degree){
 let counts=Array(degree+1).fill(0n);counts[0]=1n;
 for(let j=1;j<=degree;j++){
  const next=Array(degree+1).fill(0n);
  for(let m=0;m*j<=degree;m++){
   const choices=multiset(exponents[j],m);
   for(let i=0;i+m*j<=degree;i++)next[i+m*j]+=counts[i]*choices;
  }
  counts=next;
 }
 return counts;
}
function exactStable(limit){
 const rooted=[0n,1n];
 for(let n=2;n<limit;n++){
  rooted.push(product(rooted.map(r=>2n*r),n-1)[n-1]);
 }
 const powers=Array.from({length:limit-1},(_,j)=>j?rooted[j]+rooted[j+1]:0n);
 const out=product(powers,limit-2);
 const anchors=[1n,3n,15n,70n,346n,1705n,8586n,43504n,222633n];
 if(!anchors.every((w,i)=>out[i]===w))throw Error("stable high sector check");
 let total=0n;
 return out.map((exact,i)=>{
  total+=exact;
  return {deficit:i+2,stableFrom:2*i+3,exact,total};
 });
}

console.log(JSON.stringify(exactStable(14),(_,v)=>typeof v==="bigint"?String(v):v,2));
