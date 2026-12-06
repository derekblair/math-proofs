"use strict";
const assert=require("node:assert/strict");
let seed=0x2e11c089;function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
let cases=0,pairs=0,matches=0,nonpow=0;
for(const n of [1,2,3,4,5,7,8,11,16,17,32]){
 const s=2**Math.ceil(Math.log2(n)),N=s*s;
 for(let q=0;q<(n>16?4:26);q++){
  const w= q%5===0 ? 0n:(q%5===1 ? (1n<<90n)+3n : 33n);
  const wt=()=>BigInt((next()>>>16)%7-3)*w+BigInt(q%2===0?0:(next()>>>16)%3-1);
  const pad=20n*w+20n,M=4n*pad+1n;
  const A=[],B=[],C=[];
  for(let i=0;i<s;i++)for(let j=0;j<s;j++){
   const live=i<n&&j<n;
   A.push(live?wt():pad);B.push(live?wt():pad);C.push(live?wt():-pad);
  }
  const F=Array(N),G=Array(N),fmeta=[],gmeta=[];
  for(let i=0;i<s;i++)for(let k=0;k<s;k++){
   const x=(i^k)*s+k,y=k*s+(i^k);
   F[x]=A[i*s+k]-M*BigInt(k); G[y]=B[k*s+i]+M*BigInt(k);
   fmeta[x]=[i,k];gmeta[y]=[k,i];
  }
  let raw=0n,tri=0n,independent=0n;
  for(let x=0;x<N;x++)for(let y=0;y<N;y++){
   const [i,k]=fmeta[x],[l,j]=gmeta[y];
   const got=F[x]+G[y]<C[x^y];
   const expected=k>l||(k===l&&A[i*s+k]+B[k*s+j]<C[i*s+j]);
   assert.equal(got,expected); if(got)raw++;pairs++;
   if(k===l){assert.equal(x^y,i*s+j);matches++;}
  }
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++)
   if(A[i*s+k]+B[k*s+j]<C[i*s+j])tri++;
  for(let i=0;i<s;i++)for(let j=0;j<s;j++)for(let k=0;k<s;k++)
   if(A[i*s+k]+B[k*s+j]<C[i*s+j])independent++;
  assert.equal(independent,tri);
  assert.equal(raw-BigInt(N)*BigInt(s*(s-1)/2),tri);cases++;if(n!==s)nonpow++;
 }
}
console.log(JSON.stringify({cases,pairs,matches,nonpow}));

let residueChecks=0,fiberChecks=0;
for (let q=0;q<72;q++){
 const s=[1,2,4,8,16][q%5],N=s*s,B=Array.from({length:3},()=>Array.from({length:N},()=>BigInt((next()>>>12)%1001-500)));
 const [F,G,H]=B;let slow=0,split=0;
 for(let x=0;x<N;x++)for(let y=0;y<N;y++) if(F[x]+G[y]<H[x^y])slow++;
 for(let d=0;d<s;d++)for(let i=0;i<s;i++)for(let j=0;j<s;j++)for(let k=0;k<s;k++){
  const l=k^d,x=(i^k)*s+k,y=l*s+(j^l),z=(i^d)*s+(j^d);
  assert.equal(x^y,z);
  const E=[F[x],G[y],-H[z]]; if(E[0]+E[1]+E[2]<0n)split++;fiberChecks++;
  const ss=(t)=>E.reduce((rs,v)=>rs+(v>>BigInt(t)),0n);
  let reconstructed=ss(10)<0n?1:0;
  for(let t=10;t>0;t--){
   const bits=E.map(w=>(w>>BigInt(t-1))&1n);
   for(let b=2n;b<=3n;b++){const mapped=E.reduce((res,w,p)=>res+4n*(w>>BigInt(t))+bits[p],0n); if(mapped===-4n+b)reconstructed--;}
  }
  assert.equal(reconstructed,ss(0)<0n?1:0);residueChecks++;
 }
 assert.equal(slow,split);
}
console.log(JSON.stringify({residueChecks,fiberChecks}));
