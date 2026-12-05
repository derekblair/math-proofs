'use strict';
const assert=require('node:assert/strict');
const bad=(a,p)=>16*a<p||16*a>15*p;
function choose(p,n){
 const J=Array.from({length:p-1},(_,k)=>k+1),cnt=Array(p).fill(0),ans=[];
 const b=Array(p).fill(0);
 for(const j of J)for(let a=0;a<p;a++)if(bad(j*a%p,p))b[j]++;
 const pow=Array.from({length:p},(_,j)=>Array.from({length:n+1},(_,k)=>BigInt(p+b[j])**BigInt(k)));
 const potential=(k)=>J.reduce((s,j)=>s+(pow[j][k]<<BigInt(cnt[j])),0n);
 for(let t=0;t<n;t++){
  let lo=null,a0=0,s=0n;
  const k=n-t-1;
  for(let a=0;a<p;a++){
   let v=0n;for(const j of J)v+=pow[j][k]<<BigInt(cnt[j]+(bad(j*a%p,p)?1:0));
   s+=v;if(lo===null||v<lo){lo=v;a0=a;}
  }
  assert.equal(s,potential(k+1));
  for(const j of J)if(bad(j*a0%p,p))cnt[j]++;
  assert.equal(potential(k),lo);assert(lo*BigInt(p)<=s);
  ans.push(a0);
 }
 return {ans,max:Math.max(...cnt)};
}
let conditioning=0;
for(const [p,n] of [[11,48],[121,64],[1331,8]]){
 const a=choose(p,n);
 for(let j=1;j<p;j++){let c=0;for(const ai of a.ans)if(bad(j*ai%p,p))c++;assert(c<=a.max);}
 if(p<1331) assert(4*a.max<n);
 conditioning+=n;
}
const p=11,a=[1,2,3,4,5,6,7,8,9,10,2,4,6,8],n=a.length;
function partition(S){
 const masks=[[],[]];
 for(let i=0;i<n;i++)masks[(S>>i)&1].push(i);
 return masks.map(ix=>{
  const arr=[0];for(const i of ix){const r=arr.length;for(let k=0;k<r;k++)arr.push(arr[k]+a[i]);}
  const counts=Array(ix.length).fill(null).map(()=>Array(p).fill(0));
  for(const s of arr)counts[Math.floor(s/p)][s%p]++;
  return counts;
 });
}
let splits=0,tableaux=0,cells=0,duplicatedCells=0;
for(let S=0;S<(1<<n);S++){
 let k=0;for(let Q=S;Q;Q&=Q-1)k++;
 if(k<5||n-k<5)continue;
 splits++;
 const [A,B]=partition(S);
 for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
  const R=[];
  for(let r=0;r<p;r++)if(A[i][r]&&B[j][p-1-r])R.push(r);
  if(R.length<4)continue;
  tableaux++;
  for(const r of R)for(const s of R){
    const score=i*p+r+j*p+p-1-s-p*(i+j);
    assert.equal(score>=p-1,r>=s);
    cells++; duplicatedCells+=A[i][r]*B[j][p-1-s];
  }
 }
}
function bruteRankOne(d,m){
 const n=d*m;let M=0;
 const a=(i,j)=>Math.floor(i/m)>=Math.floor(j/m);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)M+=Number(a(i,j));
 for(let x=0;x<1<<n;x++)for(let y=0;y<1<<n;y++){
  let dist=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)
   dist+=Number(a(i,j)!==Boolean((x>>i&1)&&(y>>j&1)));
  if(dist<M)M=dist;
 }
 return M;
}
assert.equal(bruteRankOne(4,2),bruteRankOne(4,1)*4);
console.log({conditioning,splits,tableaux,cells,duplicatedCells,rankOneExhausted:[16**2,256**2]});
