'use strict';
const assert=require('node:assert/strict');let seed=0x143285de;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
function pop(x){let b=0;for(;x;x&=x-1)b++;return b;}
const fac=[1n];for(let i=1;i<=30;i++)fac.push(fac.at(-1)*BigInt(i));
function bin(n,k){return fac[n]/fac[k]/fac[n-k];}
function dp(n,pre){
 const F=(1<<n)-1,A=new Float64Array(F+1),B=new Float64Array(F+1);A[0]=1;B[F]=1;
 for(let s=0;s<=F;s++)if(A[s])for(let x=0;x<n;x++)if(!(s>>x&1)&&!(pre[x]&~s))A[s|1<<x]+=A[s];
 for(let s=F-1;s>=0;s--)if(A[s])for(let x=0;x<n;x++)if(!(s>>x&1)&&!(pre[x]&~s))B[s]+=B[s|1<<x];
 return [A,B];
}

let graphs=0,coeff=0,oriented=0,scalar=0,headCases=0,tail3=0,sharp=0;
function audit(n,pre){
 const N=n-1,F=(1<<n)-1,[A,B]=dp(n,pre);
 const X=new Float64Array(F+1);X[2]=1;
 for(let s=2;s<=F;s++)if(X[s]&&!(s&1))for(let i=1;i<n;i++)if(!(s>>i&1)&&!(pre[i]&~s))X[s|1<<i]+=X[s];
 const base=BigInt(B[1]), U=Array(n).fill(0n),V=U.slice(),D=U.slice(),E=U.slice();
 for(let s=0;s<=F;s++)if(A[s]&&!(s&1)&&B[s|1]){
  const k=pop(s),w=BigInt(A[s])*BigInt(B[s|1]),x=Boolean(s&2),y=Boolean(s&4);
  if(x&&!y)U[k]+=w;
  if(!x&&y)V[k]+=w;
  if(x&&y){const e=BigInt(X[s])*BigInt(B[s|1]);D[k]+=e;E[k]+=w-e;}
 }
 const den=fac[N]*fac[N], lhsX=Array(n).fill(0n),lhsY=lhsX.slice();
 for(let k=1;k<=N;k++)for(let l=1;l+k<=N;l++)if(U[k]&&V[l]){
   const b=fac[N-k]*fac[N-l];assert(den%b===0n);
   const mult=fac[N]*fac[N-k-l]*(den/b)*U[k]*V[l];
   lhsX[k+l]+=bin(k+l-1,l)*mult;
   lhsY[k+l]+=bin(k+l-1,k)*mult;
 }
 for(let t=2;t<=N;t++){
   assert(base*D[t]*den>=lhsX[t]);assert(base*E[t]*den>=lhsY[t]);coeff+=2;
 }
 const u=U.reduce((a,b)=>a+b,0n),v=V.reduce((a,b)=>a+b,0n),d=D.reduce((a,b)=>a+b,0n),e=E.reduce((a,b)=>a+b,0n);
 const uk=U.reduce((a,b,k)=>a+BigInt(k)*b,0n),vk=V.reduce((a,b,k)=>a+BigInt(k)*b,0n);
 assert(base*d>=uk*v);assert(base*e>=u*vk);oriented+=2;
 assert(base*(d+e)>=uk*v+u*vk);scalar++;
 return {base,u,v,d,e,uk,vk};
}
for(let z=0;z<2800;z++){
 const n=4+rng(10),pre=Array(n).fill(0);
 for(let j=3;j<n;j++){
  for(let i=0;i<j;i++)if(rng(100)<15+rng(45))pre[j]|=1<<i|pre[i];
  if(!pre[j]){let i=rng(3);pre[j]=1<<i;}
 }
 audit(n,pre);graphs++;
}
for(let m=3;m<=13;m++){
 const pre=Array(m).fill(0);for(let j=3;j<m;j++)pre[j]=1|(j===3?0:1<<(j-1)|pre[j-1]);
 const {base,u,v,d,e}=audit(m,pre);
 assert(BigInt(m-2)*base*d===BigInt(m-1)*u*v);
 assert(BigInt(m-2)*base*e===BigInt(m-1)*u*v);
 sharp++;
}
// Revisit arbitrary two-minimum posets and check the conditional rank-strengthened cutoff.
for(let z=0;z<3500;z++){
 const n=5+rng(9),pre=Array(n).fill(0);pre[2]=pre[3]=2;
 for(let j=4;j<n;j++){
  for(let i=0;i<j;i++)if(i!==1&&rng(100)<20+rng(39))pre[j]|=1<<i|pre[i];
  if(!pre[j]){let i=[0,2,3][rng(3)];pre[j]=1<<i|pre[i];}
 }
 const [_,B]=dp(n,pre),p=BigInt(B[1]),total=BigInt(B[0]);
 const qpre=pre.filter((_,i)=>i!==1).map(x=>(x&1)|((x&~3)>>>1));
 const {base,u,v,d,e,uk,vk}=audit(n-1,qpre),J=p+base;
 if(3n*p<total&&3n*(J+u)>2n*total&&3n*(J+v)>2n*total){
  headCases++;assert(1000n*p>257n*total);
  if(uk*v+u*vk>=3n*u*v){tail3++;assert(15n*p>4n*total);}
 }
}
console.log(JSON.stringify({graphs,coeff,oriented,scalar,headCases,tail3,sharp}));
