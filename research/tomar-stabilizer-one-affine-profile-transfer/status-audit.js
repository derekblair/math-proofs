'use strict';
const fs=require('node:fs');
const {chartSetup}=require('../project');
const {canonicalPlanes}=require('./planes');
const rows=f=>fs.readFileSync(f,'utf8').trim().split('\n').map(JSON.parse);
const manifest=Object.fromEntries(['MANIFEST.log','structural-transfer/CONTIGUOUS.manifest'].flatMap(rows).map(s=>[s.id,s]));
const byC=new Map(),status=new Map();
for(const f of process.argv.slice(2)){
 for(const r of rows(f)){
  const s=manifest[r.id]; if(!s)throw Error('missing manifest chart');
  if(r.pre)continue;
  const W=chartSetup(s.packet,-1,s.ordinal).states.map(x=>x.L);
  const C=canonicalPlanes(W).key;
  const count=r.signs.reduce((a,b)=>a+b,0);
  if(byC.has(C)&&byC.get(C)!==count)throw Error('same profile, different affine count');
  byC.set(C,count);
  if(status.has(r.id)&&status.get(r.id)!==count)throw Error('overlap disagrees');
  status.set(r.id,count);
 }
}
const total=status.size, zero=[...status.values()].filter(x=>!x).length;
console.log(JSON.stringify({total,zero,canonicalScope:byC.size,negativeClasses:[...byC.values()].filter(x=>!x).length,duplicateControls:total-byC.size}));
