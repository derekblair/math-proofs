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

let graphs=0,conditions=0,comparisons=0, best=1,bestData=null,sharp=0,positive=0;
for(let z=0;z<7500;z++){
 const n=5+rng(10), pre=Array(n).fill(0);
 pre[2]=pre[3]=2;
 for(let j=4;j<n;j++){
  const prior=Array.from({length:j},(_,i)=>i).filter(i=>i!==1);
  for(const i of prior)if(rng(100)<12+rng(50))pre[j]|=1<<i|pre[i];
  if(!pre[j]){const i=[0,2,3][rng(3)];pre[j]=1<<i|pre[i];}
 }
 // a=0, b=1, heads=2,3. All vertices are descendants of a or one of the heads.
 const [A,B]=dp(n,pre), nExt=BigInt(B[0]), p=BigInt(B[1]), q=BigInt(B[3]);
 const cell=[0n,0n,0n,0n], F=(1<<n)-1;
 for(let s=0;s<=F;s++)if(A[s]&&!(s&1)&&B[s|1]&&s&2){
   const w=BigInt(A[s])*BigInt(B[s|1]);cell[((s>>2)&1)*2+((s>>3)&1)]+=w;
 }
 assert.equal(cell[0],q);assert.equal(cell.reduce((v,w)=>v+w,0n),nExt-p);
 assert(q<=p);
 let [j,c,b,d]=cell;
 assert(BigInt(n-3)*q*d>=BigInt(2*(n-2))*b*c);comparisons++;
 if(b*c>0n)positive++;
 if(3n*p<nExt&&3n*(p+q+b)>2n*nExt&&3n*(p+q+c)>2n*nExt){
  conditions++;assert(1000n*p>257n*nExt);
  const r=Number(p)/Number(nExt);if(r<best){best=r;bestData={n,pre,p:String(p),nExt:String(nExt),q:String(q),cells:cell.map(String)};}
 }
 graphs++;
}
// Equality in fixed-rank odds for a chain plus two isolated heads, viewed as Q=P-b.
for(let m=3;m<=15;m++){
 const a=0,x=1,y=2;
 const pre=Array(m).fill(0);for(let j=3;j<m;j++)pre[j]=1|(j===3?0:1<<(j-1)|pre[j-1]);
 const [A,B]=dp(m,pre), c=[0n,0n,0n,0n];
 for(let s=0;s<1<<m;s++)if(A[s]&&!(s&1)&&B[s|1])c[((s>>1)&1)*2+((s>>2)&1)]+=BigInt(A[s])*BigInt(B[s|1]);
 assert(BigInt(m-2)*c[0]*c[3]===BigInt(2*(m-1))*c[1]*c[2]);sharp++;
}
console.log(JSON.stringify({graphs,conditions,comparisons,positive,sharp,best,bestData}));
