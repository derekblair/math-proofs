'use strict';
const assert=require('node:assert/strict');
const F=[0n,1n];for(let i=2;i<=220;i++)F.push(F[i-1]+F[i-2]);
let weightedScreens=0,deepChecks=0,listed=0;
for(let t=2;t<=60;t++)for(let w=1;w<2401;w++){
 let s=w;const W=[];for(let j=0;j<4;j++){W.push(BigInt(s%7));s=Math.floor(s/7)}
 const sum=g=>W.reduce((r,v,u)=>r+v*g(u&1,u>>1),0n);
 const N=sum((i,j)=>F[t+1+i+j]);
 const inv=[];for(let k=1;k<t;k++){const v=sum((i,j)=>F[k+i]*F[t-k+j]);assert(2n*v<=N); if(k>=2&&k<=t-2){assert(13n*v<=4n*N);deepChecks++}inv.push(v);}
 const cand=inv.filter((_,i)=>i<2||i>=inv.length-2);
 assert(inv.every(v=>cand.some(s=>s>=v)));weightedScreens++;
}
// Direct exact extension counts, independently of Fibonacci formulas.
for(let m=2;m<=9;m++)for(let left=0;left<2;left++)for(let right=0;right<2;right++){
 const n=9+m, x=6, C=7, y=7+m, p=Array(n).fill(0);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  if(a<C&&b<C&&(a===x||b===x))continue;
  if(a>=C&&b<y&&b===a+1)continue;
  if(a>=y&&b>=y)continue;
  if(left&&a===x&&b===C)continue;
  if(right&&a===y-1&&b===y)continue;
  p[b]|=1<<a;
 }
 const counts=[0n,0n,0n,0n];
 function extension(M,h){
  if(h.length===n){const i=h.indexOf(x)<h.indexOf(2),j=h.indexOf(x)<h.indexOf(4);counts[2*Number(i)+Number(j)]++;return;}
  for(let u=0;u<n;u++)if(!(M>>u&1)&&!(p[u]&~M))extension(M|1<<u,h.concat(u));
 }
 extension(0,[]);
 const N=counts.reduce((a,b)=>a+b);
 const W0=2n*F[m+1]+BigInt(right)*F[m];
 const d=BigInt(left)*(2n*F[m]+BigInt(right)*F[m-1]);
 assert(N===7n*W0+d);
 assert(counts[0]===2n*W0+d&&counts[1]===2n*W0&&counts[2]===0n&&counts[3]===3n*W0);
 assert(d<W0);listed++;
}
console.log({weightedScreens,deepChecks,directPosets:listed});