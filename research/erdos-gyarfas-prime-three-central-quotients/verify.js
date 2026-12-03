"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const {charts,remaining}=JSON.parse(fs.readFileSync(process.argv[2]??"charts.json","utf8"));
const E={
 k4:[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],
 tri:[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,4],[2,5]],
 k33:[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]],
 tetra1:[[0,2],[0,3],[0,4],[4,1],[1,2],[1,3],[2,3]]
};
const seen=new Set([JSON.stringify([])]),count={},left={},sources={};
function mat(M,t){
 const piv=M.map(row=>{assert(row.length===4&&row.every(x=>[0,1,2].includes(x)));return row.findIndex(x=>x!==0);});
 for(let i=0;i<M.length;i++){assert(piv[i]>=0&&M[i][piv[i]]===1&&(i===0||piv[i]>piv[i-1]));for(let j=0;j<M.length;j++)assert.equal(M[j][piv[i]],i===j?1:0);}
 const k=JSON.stringify(M);assert(!seen.has(k));seen.add(k);t[M.length]=(t[M.length]??0)+1;
}
function edge(M,q,s,t){
 const u=Math.floor(s/q),v=Math.floor(t/q),X=s%q,Y=t%q;
 if((u<5&&v===u+5)||(v<5&&u===v+5)||(u<5&&v<5&&Math.abs(u-v)===1))return X===Y;
 if(u>=5&&v>=5&&u<10&&v<10&&Math.abs(u-v)===1){
   const j=Math.min(u,v)-5,sign=Math.sign(v-u);let pow=1;
   for(const row of M){const a=Math.floor(X/pow)%3,b=Math.floor(Y/pow)%3;if((b-a-sign*row[j])%3!==0)return false;pow*=3;}return true;
 }
 return false;
}
for(const {M,source,D,paths}of charts){
 mat(M,count);const es=E[source];assert(es&&es.length===paths.length&&[2,4,8].includes(D));
 const q=3**M.length,sites=new Map(),all=new Set();
 for(let j=0;j<es.length;j++){
  const [a,b]=es[j],W=paths[j];assert.equal(W.length,D+1);
  for(const [u,x]of [[a,W[0]],[b,W[D]]]){
   if(sites.has(u)){assert.equal(sites.get(u),x);}
   else {sites.set(u,x);assert(!all.has(x));all.add(x);}
  }
  for(let i=0;i<=D;i++){
   assert(Number.isInteger(W[i])&&W[i]>=0&&W[i]<10*q);
   if(i)assert(edge(M,q,W[i-1],W[i]));
   if(i>0&&i<D){assert(!all.has(W[i]));all.add(W[i]);}
  }
 }
 sources[source]=(sources[source]??0)+1;
}
for(const M of remaining)mat(M,left);
assert.deepEqual(count,{"2":127,"3":40,"4":1});
assert.deepEqual(left,{"1":40,"2":3});
assert.equal(seen.size,212); // Gaussian row-space counts [1,40,130,40,1].
console.log(JSON.stringify({certified:count,remaining:left,sources,total:seen.size}));
