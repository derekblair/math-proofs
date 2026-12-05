'use strict';
const fs=require('node:fs');
const {chartSetup}=require('../project');
const signatures=new Map(), byPacket=new Map();
const path=process.argv[2]||'MANIFEST.log';
for(const {id,packet,ordinal} of fs.readFileSync(path,'utf8').trim().split('\n').map(JSON.parse)){
 const {states}=chartSetup(packet,-1,ordinal);
 const sign=states.map(({L})=>L.map(t=>t.reduce((m,x)=>m|(1<<x),0)).sort((a,b)=>a-b).join(',')).join(';');
 for(const [dict,key] of [[signatures,sign],[byPacket,packet.join(',')]]){
  if(!dict.has(key))dict.set(key,[]);
  dict.get(key).push(id);
 }
}
console.log(JSON.stringify({n:[...signatures.values()].reduce((s,x)=>s+x.length,0),
 distinctFixedZeroSixTypeProfiles:signatures.size,
 profilesWithDuplicates:[...signatures.values()].filter(x=>x.length>1).length,
 maxProfile:Math.max(...[...signatures.values()].map(x=>x.length)),
 distinctPackets:byPacket.size}));
