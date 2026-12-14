'use strict';
const assert=require('node:assert/strict');
const bin=(n,k)=>{if(k<0||k>n)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;};
const fact=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
// Independent exact histogram: extend individual chain-letter words; jump iff next color differs.
function jumpHist(L){
 const memo=new Map;
 const hook=(u,last)=>{let key=String(last)+':'+u.join(',');if(memo.has(key))return memo.get(key);
 let ans=[];
 for(let i=0;i<L.length;i++)if(u[i]<L[i]){let v=u.slice();v[i]++;let h=hook(v,i),d=Number(last>=0&&last!==i);h.forEach((x,j)=>ans[j+d]=(ans[j+d]||0n)+x);}
 if(!ans.length)ans=[1n];memo.set(key,ans);return ans;
 };return hook(L.map(()=>0),-1);
}
function D(L,k,h=jumpHist(L)){let n=L.reduce((a,b)=>a+b);return h.reduce((a,w,j)=>a+w*bin(n-1-j,k-1-j),0n);}
function diff(v){const out=[];while(v.length){out.push(v[0]);v=v.slice(1).map((x,i)=>x-v[i]);}return out;}
function vec(t,r){let x=[[]];for(let i=0;i<t;i++)x=x.flatMap(v=>Array.from({length:r+1},(_,j)=>[...v,j]));return x;}
function rank(A,p=1009n){A=A.map(v=>v.slice());let r=0;for(let j=0;j<A[0].length;j++){
 let i=A.findIndex((a,i)=>i>=r&&a[j]%p!==0n);if(i<0)continue;
 [A[r],A[i]]=[A[i],A[r]];
 for(let i=r+1;i<A.length;i++){let x=A[i][j],y=A[r][j];for(let k=j;k<A[i].length;k++)A[i][k]=(y*A[i][k]-x*A[r][k])%p;}
 r++;}return r;}
let comparisons=0, ranks=[];
for(const [t,k] of [[1,2],[1,4],[1,6],[2,3],[2,7],[3,10]]){
 let r=Math.floor((k-t-1)/(2*t)),X=vec(t,r),A=[],B=[];
 for(let a of X){const rowA=[],rowB=[];for(let b of X){
   const L=a.map((x,i)=>x+b[i]+1);
   const maxSlack=k-t;
   const vals=Array.from({length:maxSlack},(_,z)=>D([z+1,...L],k));
   const byJump=Array.from({length:maxSlack},(_,z)=>{
     const v=Array.from({length:k+1},(_,z0)=>jumpHist([z0+1,z+1,...L])[2*k]||0n);
     return diff(v)[k];
   });
   assert.deepEqual(byJump,vals);comparisons+=maxSlack;
   const row=diff(vals).reduce((a,b,i)=>a+b*fact(i+1),0n);
   let check=0n;function f(i,S,M){if(i===t){check+=fact(k)*M/S;return;}for(let m=1;m<=L[i];m++)f(i+1,S*fact(m),M*bin(L[i]-1,m-1));}f(0,1n,1n);
   assert.equal(row,check);rowA.push(row);
   rowB.push(diff(byJump).reduce((a,b,i)=>a+b*fact(i+1),0n));
 }A.push(rowA);B.push(rowB);}
 assert.equal(rank(A),X.length);assert.equal(rank(B),X.length);
 ranks.push([t,k,r,X.length]);
}
console.log(JSON.stringify({comparisons,ranks}));
