'use strict';
const assert=require("node:assert/strict");
const verify=(n,B)=>{
 const A=Array.from({length:n},()=>[]),G=Array.from({length:n},(_,x)=>[(x+1)%n,(x+n-1)%n]);
 if(B.length!==n)throw Error("blue edge count");
 for(const [a,b] of B){if(a===b||G[a].includes(b))throw Error("not simple disjoint");A[a].push(b);A[b].push(a);G[a].push(b);G[b].push(a);}
 if(A.some(x=>x.length!==2))throw Error("not quartic");
 let cuts=0,minCut=99,badCut=null;
 for(let S=1;S<(1<<n);S+=2){
  const B0=Array.from({length:n},(_,i)=>i).filter(i=>S>>i&1);
  if(B0.length<2||B0.length>n-2)continue;
  const b=B0.reduce((v,i)=>v+G[i].filter(u=>!(S>>u&1)).length,0);
  cuts++;if(b<minCut){minCut=b;badCut=B0;}
 }
 let intervals=0,minDef=99,small=null;
 for(let a=0;a<n;a++)for(let k=1;k<=n-2;k++){
  const b=(a+k)%n,seen=new Set(Array.from({length:k-1},(_,i)=>(a+1+i)%n));let d=0;
  for(let i=0;i<n;i++)if(!seen.has(i)){
   const q=[i];seen.add(i);
   for(let j=0;j<q.length;j++)for(const u of A[q[j]])if(!seen.has(u)){q.push(u);seen.add(u);}
   if(q.length%2&&!q.includes(a)&&!q.includes(b))d++;
  }
  intervals++;if(d<minDef){minDef=d;small=[a,k];}
 }
 let H=0,alt=null;const ord=[0],dfs=(v,S)=>{if(ord.length===n){if(ord[1]<v&&G[v].includes(0)){H++;if(ord.some((x,i)=>x!==i))alt??=ord.slice();}return;}
 for(const u of G[v])if(!(S>>u&1)){ord.push(u);dfs(u,S|1<<u);ord.pop();}};
 dfs(0,1);
 return {n,cuts,minCut,badCut,intervals,minDef,small,H,alt};
};
const x14=verify(14,[[10,8],[8,12],[12,10],[7,5],[5,2],[2,7],[13,4],[4,1],[1,13],[0,6],[6,11],[11,3],[3,9],[9,0]]),x15=verify(15,[[0,2],[2,10],[10,0],[3,5],[5,13],[13,3],[6,8],[8,1],[1,6],[9,11],[11,4],[4,9],[12,14],[14,7],[7,12]]);
assert.deepEqual([x14.cuts,x14.minCut,x14.intervals,x14.minDef,x14.H],[8177,6,168,1,241]);
assert.deepEqual([x15.cuts,x15.minCut,x15.intervals,x15.minDef,x15.H],[16368,6,195,1,331]);
const H=[0,2,1,8,6,7,14,12,13,5,3,4,11,9,10],B=[[0,2],[2,10],[10,0],[3,5],[5,13],[13,3],[6,8],[8,1],[1,6],[9,11],[11,4],[4,9],[12,14],[14,7],[7,12]];
assert.equal(new Set(H).size,15);
assert(H.every((x,i)=>{const y=H[(i+1)%15];return [1,14].includes(Math.abs(x-y))||
 B.some(([a,b])=>a===x&&b===y||a===y&&b===x);}));
const color=Array(15).fill(-1);
for(let j=0;j<5;j++)for(const v of [3*j,(3*j+2)%15,(3*j+10)%15])color[v]=j;
let p=0;const seq=[];
for(let i=0;i<15;i++){seq.push(Math.min(p,31^p));p^=1<<color[i];}
assert.equal(p,31);assert.equal(new Set(seq).size,15);
console.log({x14,x15,foldedPrefix:seq});
