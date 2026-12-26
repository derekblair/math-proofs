"use strict";
let words=0, laws=0, caps=0, strict=0;
const pow=(x,k)=>x**BigInt(k);
const bc=(n,k)=>{let a=1;for(let j=1;j<=Math.min(k,n-k);j++)a=a*(n+1-j)/j;return a};
const pts=[[1,5],[1,3],[1,2],[2,3],[4,5],[1,1]];
for(let n=1;n<=8;n++)for(const [p,q] of pts) {
 const rp=BigInt(q-p), pp=BigInt(p), qq=BigInt(q);
 const mass=Array.from({length:1<<n},(_,m)=>{let k=0;for(let j=0;j<n;j++)if(m&(1<<j))k++;return pow(pp,k)*pow(rp,n-k)});
 let max=pow(qq,n)-pow(rp,n);
 for(let d=1;d<n;d+=2)max+=BigInt(n-d)*pp*pp*pow(rp,d-1)*pow(qq,n-d-1);
 let a=0;for(let j=1;j<n;j+=2)a|=1<<j;
 for(let x=0;x<(1<<n);x++) {
  let z=0n,pairs=pow(qq,n)-pow(rp,n);
  for(let m=1;m<(1<<n);m++){let b=0,last=-1;for(let j=0;j<n;j++)if(m&(1<<j)){let t=(x>>j)&1;if(t!==last)b++;last=t;}z+=BigInt(b)*mass[m];}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(((x>>i)^(x>>j))&1){let d=j-i;pairs+=pp*pp*pow(rp,d-1)*pow(qq,n-d-1);}
  if(z!==pairs||z>max||(x===a&&z!==max))throw Error('run mismatch');words++;if(z<max)strict++;
 }
 laws++;
}
for(let B=1;B<=5;B++) {
 for(let code=0;code<4**B;code++) {
  let v=Array.from({length:B},(_,j)=>1+((code>>(2*j))&3)), M=v.reduce((a,b)=>a+b,0);
  let occ=Array(M+1).fill(0),go=(i,k)=>{if(i===B){occ[k]++;return}for(let t=1;t<=v[i];t++)go(i+1,k+t)};go(0,0);
  for(let K=B;K<=M;K++){if(occ[K]>bc(M-K+B-1,B-1))throw Error('composition');caps++;}
 }
}
if(laws!==48||words!==3060||strict!==2964||caps!==10922)throw Error('coverage mismatch');
console.log(JSON.stringify({laws,words,strict,caps}));
// expected {"laws":48,"words":3060,"strict":2964,"caps":10922}
