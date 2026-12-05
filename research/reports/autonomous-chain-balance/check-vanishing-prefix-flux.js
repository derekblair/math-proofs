'use strict';
const assert=require("node:assert/strict");
function fixture(m){
 const n=2*m+1,C=Array.from({length:n+1},(_,i)=>Array(i+1).fill(1n));
 for(let i=2;i<=n;i++)for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
 const bin=(a,b)=>b<0||b>a?0n:C[a][b],E=bin(n,m);
 assert.equal(E%2n,1n);
 const Q=[];
 for(let t=0;t<=n;t++){
  const a=t+1;Q[t]=Array(a+1).fill(0n);
  for(let j=t;j>=0;j--)Q[t][j]=Q[t][j+1]+bin(t,j)*bin(n-t,m-j);
  assert.equal(Q[t][0],E);
 }
 const num=Array(n+2).fill(0n),den=Array(n+2).fill(0n);
 let pairs=0,balanced=0;
 for(let i=1;i<=m;i++)for(let j=1;j<=m+1;j++){
  const inv=i<j?E-Q[i+j-1][i]:Q[i+j-1][i],A=2*i,B=2*j-1,u=Math.min(A,B),v=Math.max(A,B);
  assert(inv*2n<E);
  if(inv*3n>=E)balanced++;
  num[u]+=inv;num[v]-=inv;den[u]++;den[v]--;pairs++;
 }
 let a=0n,b=0n,highNum=0n,highDen=1n,at=null;
 for(let t=1;t<n;t++){
  a+=num[t];b+=den[t];assert(b>0); const u=BigInt(Math.ceil(t/2)); assert.equal(a*BigInt(m+2),E*u*(BigInt(m+1)-u));
  if(a*highDen>highNum*(b*E)){highNum=a;highDen=b*E;at=t;}
 }
 const scaled=Number(highNum*BigInt(m)*1000000000n/highDen)/1000000000;
 assert.equal(highNum*BigInt(m+2),highDen);
 return {m,pairs,cuts:n-1,balanced,at,scaled};
}
console.log([1,3,7,15,31,63,127,255].map(fixture));
