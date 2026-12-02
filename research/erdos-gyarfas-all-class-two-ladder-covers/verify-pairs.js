"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const B=JSON.parse(fs.readFileSync(process.argv[2]??"rank-two-witnesses.json","utf8"));
const templates={
 ladder:[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],
 barbell1:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],
 barbell2:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]]
};
function verify({name,m,W}){
 const E=templates[name];assert(E);assert.equal(W.length,64);
 const mod=v=>m?(v%m+m)%m:v;
 const X=[0,0],T=[[0,0],[0,0]],positions=[];
 const collisions=new Set(),buckets=new Map();
 for(let i=0;i<W.length;i++){
  const u=W[i],v=W[(i+1)%W.length];
  const e=E.find(([a,b])=>a===u&&b===v||a===v&&b===u);assert(e);
  const b=[u,mod(X[0]),mod(X[1])].join("/");
  const a=X.join("/"),k=b+"/"+mod(T[1][0]);
  assert(!collisions.has(k));collisions.add(k);
  assert(!buckets.has(b)||buckets.get(b)===a);buckets.set(b,a);
  positions.push([u,...X,T[1][0]]);
  const j=e[2],sign=e[0]===u?1:-1;
  if(j>=0){
   // Full tensor multiplication is distinct from the searcher's lower-triangle update.
   for(let i=0;i<2;i++)T[i][j]+=X[i]*sign;
   if(sign<0)T[j][j]++;
   X[j]+=sign;
  }
  assert.equal(T[0][0],(X[0]*(X[0]-1)/2)||0);
  assert.equal(T[1][1],(X[1]*(X[1]-1)/2)||0);
  assert.equal(T[0][1]+T[1][0],(X[0]*X[1])||0);
 }
 assert(X.every(x=>x===0));
 assert(T.flat().every(x=>mod(x)===0));
 const cap=[0,0,0];let sameBasePairs=0;
 for(let i=0;i<positions.length;i++)for(let j=i+1;j<positions.length;j++)if(positions[i][0]===positions[j][0]){
  sameBasePairs++;
  for(let k=0;k<3;k++)cap[k]=Math.max(cap[k],Math.abs(positions[i][k+1]-positions[j][k+1]));
 }
 if(m===0)assert(cap.every(x=>x<=5));
 return {name,m,cap,sameBasePairs,cycle:collisions.size};
}
assert.equal(B.length,12);
for(const name of Object.keys(templates))assert.deepEqual(B.filter(r=>r.name===name).map(r=>r.m).sort(),[0,3,4,5]);
for(const x of B)console.log(JSON.stringify(verify(x)));
