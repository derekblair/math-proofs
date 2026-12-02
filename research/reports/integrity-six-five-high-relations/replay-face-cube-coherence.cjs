'use strict';
const assert=require('node:assert/strict');

const forbidden=[3,12,48,21,42];
const legal=x=>!forbidden.some(f=>(x&f)===f);
const S=Array.from({length:64},(_,x)=>x).filter(legal);
assert.equal(S.length,25);
for(let i=0;i<6;i++)assert.equal(S.filter(x=>x>>i&1).length,8);
let squareFailures=0;
for(const x of S){
 const A=Array.from({length:6},(_,i)=>i).filter(i=>legal(x^1<<i));
 const conflict=A.map(()=>[]);
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
  if(legal(x^1<<A[i]^1<<A[j])) continue;
  conflict[i].push(j);conflict[j].push(i);squareFailures++;
 }
 assert(conflict.every(a=>a.length<=2));
 const seen=new Set();
 function dfs(i,p){assert(!seen.has(i));seen.add(i);for(const k of conflict[i])if(k!==p)dfs(k,i);}
 for(let i=0;i<A.length;i++)if(!seen.has(i))dfs(i,-1);
}
assert.equal(squareFailures,27);
for(const triple of [21,42]){
 assert(!legal(triple));
 for(let i=0;i<6;i++)if(triple>>i&1)assert(legal(triple^1<<i));
}
console.log({support:S.length,marginals:S.filter(x=>x&1).length,squareFailures});
