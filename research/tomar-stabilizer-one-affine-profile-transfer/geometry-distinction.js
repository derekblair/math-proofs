'use strict';
const fs=require('node:fs');
const {chartSetup}=require('../project');
const {canonicalPlanes}=require('./planes');
const rows=f=>fs.readFileSync(f,'utf8').trim().split('\n').map(JSON.parse);
const manifest=Object.fromEntries(['MANIFEST.log','structural-transfer/CONTIGUOUS.manifest'].flatMap(rows).map(s=>[s.id,s]));
const byC=new Map();
for(const f of process.argv.slice(2))for(const s of rows(f)){
 const m=manifest[s.id]; if(!m)throw Error('missing manifest chart');
 const W=chartSetup(m.packet,-1,m.ordinal).states.map(x=>x.L);
 const key=canonicalPlanes(W).key;
 if(!byC.has(key))byC.set(key,[]);
 byC.get(key).push({m,s});
}
let mixedPre=0,mixedConcrete=0;
let sample=null;
for(const rows of byC.values()){
 const A=rows.find(x=>x.s.pre), B=rows.find(x=>!x.s.pre);
 if(A&&B)mixedPre++;
 const positive=rows.filter(x=>x.s.ext>0);
 const outcomes=new Set(positive.map(x=>JSON.stringify(x.s.losses)));
 if(outcomes.size>1){mixedConcrete++;sample??=[positive[0],positive.find(x=>JSON.stringify(x.s.losses)!==JSON.stringify(positive[0].s.losses))];}
}
console.log(JSON.stringify({mixedPre,mixedConcrete,sample}));
