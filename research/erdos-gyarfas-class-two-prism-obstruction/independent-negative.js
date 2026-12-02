"use strict";
const assert=require("node:assert/strict"), P=1000003;
const mod=v=>(v%P+P)%P;
// Reverse-order tree, with a distinct canonical chord basis.
function make(n,prism){
 const V=2*n,E=[];
 for(let j=0;j<n;j++)E.push([j,j+n]);
 for(let j=0;j<n-1;j++)E.push([j,j+1],[j+n,j+n+1]);
 if(prism)E.push([n-1,0],[2*n-1,n]);
 E.reverse();
 const R=Array.from({length:V},()=>[]),D=Array.from({length:V},(_,i)=>i);
 let d=0;
 for(const [u,v] of E){
  let j=-1;
  if(D[u]===D[v])j=d++;
  else {const a=D[u],b=D[v];for(let i=0;i<V;i++)if(D[i]===b)D[i]=a;}
  R[u].push([v,j,1]);R[v].push([u,j,-1]);
 }
 return {R,d};
}
function isExactCycle(G,W){
 const {R,d}=G, a=Array(d).fill(0), z=Array.from({length:d},()=>Array(d).fill(0));
 const seen=new Set();
 for(let i=0;i<W.length;i++){
  const u=W[i],v=W[(i+1)%W.length],k=JSON.stringify([u,a,z]);
  if(seen.has(k))return false;seen.add(k);
  const [,j,s]=R[u].find(r=>r[0]===v);
  if(j<0)continue;
  for(let k=0;k<d;k++)z[k][j]+=a[k]*s;
  if(s<0)z[j][j]++;
  a[j]+=s;
 }
 return a.every(x=>x===0)&&z.every(r=>r.every(x=>x===0));
}
function independent(n,number,prism=false){
 const G=make(n,prism),{R,d}=G,codes=new Map(),length=number/2;
 const wx=Array.from({length:d},(_,j)=>mod(87391*(j+3)**3+1163));
 const wy=Array.from({length:d},(_,j)=>mod(43103*(j+5)**2+173));
 let total=0,hits=0;
 const W=[0];
 function dfs(u,prev,left,x,y,z){
  if(!left){
   total++;const key=[u,x,y,z].join("/"), B=codes.get(key)??[];
   for(const U of B){hits++;assert(!isExactCycle(G,W.concat(U.slice(1,-1).reverse())));}
   if(!B.length)codes.set(key,B);B.push(W.slice());return;
  }
  for(const [v,j,s] of R[u])if(v!==prev){
   W.push(v);
   if(j<0)dfs(v,u,left-1,x,y,z);
   else dfs(v,u,left-1,mod(x+s*wx[j]),mod(y+s*wy[j]),mod(z+(s<0?wx[j]*wy[j]:0)+s*x*wy[j]));
   W.pop();
  }
 }
 dfs(0,-1,length,0,0,0);
 return {prism,n,number,total,hits};
}
for(const length of [4,8,16,32])console.log(JSON.stringify(independent(17,length)));
for(let n=6;n<=16;n++)for(const length of [4,8,16,32])console.log(JSON.stringify(independent(n,length,true)));
