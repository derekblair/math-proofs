"use strict";
const expect=[0,1,2,7,26,107,458,2058,9498,44947,216598];
const R=[0n,1n];
function choose(n,j){let m=1n;for(let i=1;i<=j;i++)m=m*(n-BigInt(j)+BigInt(i))/BigInt(i);return m;}
for(let n=2;n<=10;n++){
 let p=Array(n).fill(0n);p[0]=1n;
 for(let k=1;k<n;k++){
  let a=Array(n).fill(0n);
  for(let j=0;j*k<n;j++){
   const b=choose(2n*R[k]+BigInt(j)-1n,j);
   for(let i=0;i+j*k<n;i++)a[i+j*k]+=b*p[i];
  }
  p=a;
 }
 R.push(p[n-1]);
}
if(R.map(Number).join()!==expect.join())throw Error('exact rooted counts');
console.log(JSON.stringify({roots:R.map(Number)}));
