"use strict";
const A=require("node:assert/strict");
const below=(u,v)=>u.every((x,i)=>x<=v[i]);
const unique=v=>[...new Map(v.map(x=>[x.join(","),x])).values()];
function matchWidth(v){
 const edges=v.map((x,i)=>v.map((y,j)=>i!==j&&below(x,y)?j:-1).filter(i=>i>=0));
 const m=Array(v.length).fill(-1);
 const go=(i,seen)=>{for(const j of edges[i])if(!seen.has(j)){
   seen.add(j);if(m[j]===-1||go(m[j],seen)){m[j]=i;return true;}
 }return false;};
 let n=0;for(let i=0;i<v.length;i++)if(go(i,new Set()))n++;
 const next=Array(v.length).fill(-1);for(let j=0;j<m.length;j++)if(m[j]>=0)next[m[j]]=j;
 let seen=new Set(), paths=[];
 for(let j=0;j<m.length;j++)if(m[j]===-1){
   const p=[];for(let k=j;k!==-1;k=next[k]){A.ok(!seen.has(k));seen.add(k);p.push(k);}paths.push(p);
 }
 A.equal(seen.size,v.length);A.equal(paths.length,v.length-n);
 return paths;
}
function partitions(n){
 let all=[];
 const rec=(j,t)=>{if(j===n){all.push(t.map(q=>q.slice()));return;}
  for(const k of t){k.push(j);rec(j+1,t);k.pop();}
  t.push([j]);rec(j+1,t);t.pop();
 };rec(0,[]);return all;
}
function tuples(m,s){let a=[[]];for(let i=0;i<m;i++)a=a.flatMap(x=>s.map(y=>[...x,y]));return a;}
const P=Array.from({length:5},(_,n)=>partitions(n));
let matrices=0, relations=0, partitionsChecked=0;
for(const x of tuples(8,[1,2,3])){
 const v=unique([x.slice(0,2),x.slice(2,4),x.slice(4,6),x.slice(6,8)]);
 const histories=tuples(2,[0,1,2]);
 const E=v.map(z=>histories.map(d=>z.some((t,i)=>d[i]>=t)));
 const imp=(x,y)=>E[y].every((b,k)=>!b||E[x][k]);
 for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++){
  A.equal(imp(i,j),below(v[i],v[j]));relations++;
 }
 let optimum=Infinity;
 for(const q of P[v.length]){
  if(q.every(block=>block.every(i=>block.every(j=>imp(i,j)||imp(j,i)))))
    optimum=Math.min(optimum,q.length);
  partitionsChecked++;
 }
 let antichain=0;
 for(let u=0;u<1<<v.length;u++){
  const z=v.map((_,i)=>i).filter(i=>u>>i&1);
  if(z.every(i=>z.every(j=>i===j||(!imp(i,j)&&!imp(j,i)))))antichain=Math.max(antichain,z.length);
 }
 A.equal(matchWidth(v).length,optimum);A.equal(antichain,optimum);matrices++;
}
const C=Array.from({length:4096},(_,i)=>4095-i).filter(x=>x.toString(2).split("1").length===7).slice(0,512);
const U=Array.from({length:12},(_,a)=>C.map(x=>!!(x&(1<<a))));
for(let a=0;a<12;a++)for(let b=0;b<12;b++)if(a!==b)
 A.ok(U[b].some((z,i)=>z&&!U[a][i]));
const fixture=U.flatMap(p=>Array.from({length:31},(_,j)=>p.map(z=>z?j+1:32)));
const got=matchWidth(fixture);
A.equal(got.length,12);A.ok(got.every(p=>p.length===31));
const staticCosts=[1,4,8,31].map(L=>got.reduce((x,y)=>x+Math.ceil(y.length/L)*32,0));
A.deepEqual(staticCosts,[11904,3072,1536,384]);
// Nested-profile caution: when r is smaller than incidence height, width
// need not equal profile count. A product of a 4-chain and 2-chain is width 2.
const p2=Array.from({length:4},(_,a)=>[1,2].map(b=>[b,...Array.from({length:3},(_,i)=>i<a?b:3)] )).flat();
A.equal(matchWidth(p2).length,2);
console.log("PASS: "+matrices+" matrices; "+relations+" implication pairs; "+partitionsChecked+" independently enumerated partitions");
console.log("PASS: 512 fixture supports; 372 classes; 12 chains of 31; width 12");
console.log("PASS: seed-byte optima 11904 / 3072 / 1536 / 384 at caps 1 / 4 / 8 / 31; r<height example width 2");
