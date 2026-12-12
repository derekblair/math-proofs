'use strict';
const assert=require('node:assert/strict');
let seed=0x6a09e667;
function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
function check(pre){const n=pre.length, M=(1<<n)-1;
 const e=new Array(M+1).fill(0n);e[0]=1n;
 // e[S]: number of orders of the induced subset S.
 for(let S=1;S<=M;S++)for(let j=0;j<n;j++)if((S>>j&1)&&!(pre[j]&S))e[S]+=e[S^(1<<j)];
 const mins=Array.from({length:n},(_,j)=>j).filter(j=>!pre[j]);
 for(let ii=0;ii<mins.length;ii++)for(let jj=ii+1;jj<mins.length;jj++){
 const v=mins[ii],u=mins[jj],a=1<<v,b=1<<u,R=M^a^b;
 const A0=e[M^a],B0=e[M^b],D=e[R];
 // Contract v,u into one minimal block, with union of strict successors.
 const cs=pre.map((p,j)=>p&b?(p^b)|a:p);
 function count(P,S){const f=new Map([[0,1n]]);function F(T){if(f.has(T))return f.get(T);let z=0n;for(let j=0;j<n;j++)if((T>>j&1)&&!(P[j]&T))z+=F(T^(1<<j));f.set(T,z);return z;}return F(S);}
 const C=count(cs,M^b);
 const ap=pre.slice();ap[u]|=a;
 const A=count(ap,M),B=e[M]-A;
 const N=BigInt(n),L=N-1n;
 assert(2n*L*D*A>=N*A0*C);assert(L*D*A<=N*A0*C);
 assert(2n*L*D*B>=N*B0*C);assert(L*D*B<=N*B0*C);
 assert(2n*A*B0>=B*A0);assert(A*B0<=2n*B*A0);
 if(A0>=B0)assert(3n*A>=A+B);
 if(A0===B0)assert(3n*A>=A+B&&3n*B>=A+B);
 pairs++;
 const margin=Number(A*B0)/Number(B*A0);if(margin<min){min=margin;fixture={pre,v,u,A:String(A),B:String(B),A0:String(A0),B0:String(B0)};}
 }
 fixtures++;
}
let pairs=0,fixtures=0,min=Infinity,fixture=null;
for(let n=2;n<=14;n++)for(let t=0;t<250;t++){
 const pre=new Array(n).fill(0); const p=1+rnd()%95;
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd()%100<p)pre[j]|=(1<<i)|pre[i];
 check(pre);
}
// For tied first probabilities the sharpness example C_m parallel (A_r ordinal C_{r(m-1)}).
function bin(n,k){let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}
let family=[];
for(const m of [2,3,5,10,20,50])for(const r of [3,10,100,1000]){
 const n=m*(r+1);
 const den=BigInt(r)*bin(n,m);
 const num=den-(bin(n,m+1)-bin(n-r,m+1));
 assert(3n*num>=den);
 family.push([m,r,Number(num*1000000n/den)/1e6]);
}
console.log(JSON.stringify({fixtures,pairs,min,fixture,family},null,2));