"use strict";
const R=[0n,1n];
const bin=(c,j)=>{let a=1n;for(let i=1;i<=j;i++)a=a*(c+BigInt(i)-1n)/BigInt(i);return a;};
for(let n=2;n<=14;n++){
 let z=Array(n).fill(0n);z[0]=1n;
 for(let k=1;k<n;k++){
  const p=Array(n).fill(0n);
  for(let j=0;j*k<n;j++)for(let i=0;i+j*k<n;i++)p[i+j*k]+=z[i]*bin(2n*R[k],j);
  z=p;
 }
 R.push(z[n-1]);
}
let E=0n;
for(let j=1;j<14;j++)E+=R[j]*R[14-j];
const T=R[14]-E,S=R[7],V=(T+S)/2n;
if(R[14]!==132856766n||T!==10598452n||S!==2058n||(T+S)%2n!==0n||V!==5300255n)throw Error("unrooted inventory");
console.log(JSON.stringify({rooted:R.map(String),edgeRooted:String(E),unrootedBeforeReversal:String(T),selfDual:String(S),classes:String(V),highClasses:3524628,lowClasses:String(V-3524628n)}));
