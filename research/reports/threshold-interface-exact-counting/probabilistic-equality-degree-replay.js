'use strict';
function ok(x,s){if(!x)throw Error(s);}
const mod=(x,p)=>((x%p)+p)%p, pop=x=>{let n=0;for(;x;x&=x-1)++n;return n;};
function choose(n,k){if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;++i)z=z*BigInt(n-i+1)/BigInt(i);return z;}
let alias=0, polyChecks=0, digitChecks=0, rangeChecks=0, uniforms=0;
for(const p of [2,3,5,7]){
 for(let z=p;z<=150;z*=p){
  let k=z-1;
  for(let s=0;s<=k;++s) {ok(choose(k+z-s,k-s)%BigInt(p)===1n,'Lucas slice alias');++alias;}
 }
 const M=p*p, d=p, B=[-2,-1,0,1];
 for(let q=0;q<13;++q){
  let c=mod(5*q-7,M),a=Array.from({length:5},(_,i)=>mod((q+2)*(i*i+3)-17*i,M));
  let co=Array.from({length:6},(_,i)=>Array.from({length:d+1},(_,u)=>Number(choose(i?a[i-1]:c,u)%BigInt(p))));
  for(let x=0;x<32;++x){
   let P=Array(d+1).fill(0);P[0]=1;
   for(let i=0;i<=5;++i)if(i===0||(x>>(i-1)&1)){
    const V=Array(d+1).fill(0);
    for(let j=0;j<=d;++j)for(let k=0;k<=j;++k)V[j]=mod(V[j]+co[i][k]*P[j-k],p);
    P=V;
   }
   let U=c+a.reduce((t,v,i)=>t+v*(x>>i&1),0);
   ok(P[1]===U%p&&P[d]===Math.floor(U/p)%p,'weighted Lucas digits');digitChecks+=2;
   let E=0;for(const b of new Set(B.map(j=>mod(j,M)))){
    let prod=1;
    for(let j=0;j<2;++j)prod*=1-(mod((j?P[d]:P[1])-Math.floor(b/p**j)%p,p)===0?0:1);
    E+=prod;
   }
   ok(E===Number(B.some(b=>mod(b,M)===U%M)),'disjoint band');++rangeChecks;
  }
 }
 for(let L=p;L<=125;L*=p){
  for(let q=-L+1;q<L;++q)if(q){
   const cnt=Array(M).fill(0);
   for(let r=0;r<M*L;++r) ++cnt[mod(Math.floor(r*q/L),M)];
   ok(cnt.every(x=>x===L),'uniform high digit');++uniforms;
  }
 }
}
for(const p of [2,3,5]){
 const z=p===2?4:p===3?3:5,k=z-1,t=k+z;
 const coeff=Array.from({length:1<<t},(_,i)=>pop(i)<=k?mod(Math.imul(i+13,31)^Math.imul(i+5,11),p):0);
 function evalAt(x){let s=0;for(let m=x;;m=(m-1)&x){s=mod(s+coeff[m],p);if(m===0)break;}return s;}
 let sum=0;
 for(let x=0;x<1<<t;++x)if(pop(x)===k){sum=mod(sum+evalAt(x),p);++polyChecks;}
 ok(sum===evalAt((1<<t)-1),'full nonsymmetric monomial identity');
}
console.log({alias,polyChecks,digitChecks,rangeChecks,uniforms});
