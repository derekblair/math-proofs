'use strict';
const {G,quotient}=require('./groups.cjs');
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function net(w){
 const W=w.interior.map((p,j)=>{
  const [a,b]=pairs[j],path=[w.branch[a],...p,w.branch[b]].map(x=>x&3),v=[0,0,0];
  for(let i=1;i<path.length;i++){const a=path[i-1],b=path[i],j=pairs.findIndex(([x,y])=>Math.min(a,b)===x&&Math.max(a,b)===y);if(j>=3)v[j-3]+=a<b?1:-1;}
  return v;
 });
 return [[0,3,1],[0,4,2],[1,5,2]].map(([i,j,k])=>W[i].map((x,l)=>x+W[j][l]-W[k][l]));
}
function rank(v){
 const [a,b,c]=v;if(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))return 3;
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let k=0;k<3;k++)for(let l=k+1;l<3;l++)if(v[i][k]*v[j][l]!==v[i][l]*v[j][k])return 2;
 return v.flat().some(Boolean)?1:0;
}
if(require.main===module){
 const fs=require('node:fs');for(const F of process.argv.slice(2)){const A=fs.readFileSync(F,'utf8').trim().split('\n').map(JSON.parse);let z={};for(const a of A)if(a.w){const k=rank(net(a.w));(z[k]??=[]).push(a.H);}console.error(F,Object.fromEntries(Object.entries(z).map(([k,v])=>[k,v.length])));}
}
module.exports={net,rank};
