"use strict";
const assert=require("node:assert/strict");
const W=[1,2,5,4,3,0,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,5,2,1,0,3,4,5,2,1,4,3,0,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0];
// Top rail and rungs are the tree. Bottom edges 3->4 and 4->5 are the two generators.
const E=[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]];
const at=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const groupPoint=(u,x,Z,m)=>JSON.stringify([u,...x.map(m),...Z.flat().map(m)]);
for(const p of [0,67]){
 const mod=x=>p?((x%p)+p)%p:x;
 const x=[0,0],Z=at(2,()=>[0,0]),seen=new Set(),range=[];
 for(let i=0;i<W.length;i++){
  const a=W[i],b=W[(i+1)%W.length],e=E.find(e=>(e[0]===a&&e[1]===b)||(e[0]===b&&e[1]===a));
  assert(e);const v=groupPoint(a,x,Z,mod);assert(!seen.has(v));seen.add(v);
  if(e[2]===-1)continue;
  const j=e[2],s=e[0]===a?1:-1;
  for(let k=0;k<2;k++)Z[k][j]+=s*x[k];
  if(s<0)Z[j][j]++;
  x[j]+=s;
  range.push([...x,...Z.flat()]);
 }
 assert.equal(W.length,64);assert.equal(seen.size,64);
 assert(x.every(a=>mod(a)===0)&&Z.flat().every(a=>mod(a)===0));
 console.log(JSON.stringify({modulus:p,distinct:seen.size,min:Math.min(...range.flat()),max:Math.max(...range.flat())}));
}
