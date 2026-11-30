'use strict';
const fs=require('node:fs');
const {chartSetup}=require('../project');
const {canonicalPlanes:canonical,action,image}=require('./planes');
const histories=new Map();
let maxNodes=0,totalNodes=0,table=0,chart=0;
for(const path of process.argv.slice(2)){
 for(const {id,packet,ordinal} of fs.readFileSync(path,'utf8').trim().split('\n').map(JSON.parse)){
  const W=chartSetup(packet,-1,ordinal).states.map(x=>x.L);
  const C=canonical(W);
  if(chart%13===0){
   const pi=[0,7,4,1,8,5,2,6,3].map(x=>(x+chart)%9);
   const r=canonical(image(W.map(g=>g.slice().reverse().map(h=>h.map(x=>pi[x]))),action[chart%24]));
   if(r.key!==C.key)throw Error('not invariant');
  }
  maxNodes=Math.max(maxNodes,C.nodes); totalNodes+=C.nodes;table+=C.planeCandidates;chart++;
  if(!histories.has(C.key))histories.set(C.key,new Map());
  histories.get(C.key).set(id,path);
 }
}
console.log(JSON.stringify({entered:chart,uniqueCharts:[...histories.values()].reduce((a,x)=>a+x.size,0),
 profiles:histories.size,duplicates:[...histories.values()].filter(x=>x.size>1).length,
 maxProfile:Math.max(...[...histories.values()].map(x=>x.size)),maxNodes,totalNodes,meanPlaneOptions:table/chart}));
