'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const {fullCharts}=require('./generic-chart');
const N=62643,lo=Number(process.argv[2]),hi=Number(process.argv[3]);
if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||lo>=hi||hi>N)throw Error('bad s2 scope');
const inp='S2-MASTER.log';
const packets=fs.readFileSync(inp,'utf8').split('\n').filter(x=>x.startsWith('{"packet"')).map(JSON.parse).filter(x=>x.automorphism===2);
if(packets.length!==2847||packets.reduce((a,b)=>a+b.n,0)!==N)throw Error('incomplete s2 scope');
let j=0,base=0,G;
for(let i=lo;i<hi;i++){
 const rank=i;
 while(rank>=base+packets[j].n){base+=packets[j++].n;G=undefined;}
 const r=packets[j],{packet,n:length}=r;
 G??=fullCharts(packet);
 if(G.zeroStab!==2||G.physical!==r.literal||G.reps.length!==length)throw Error('s2 orbit disagreement');
 const ordinal=G.reps[rank-base].ordinal;
 const id=crypto.createHash('sha256').update(`tomar-s2-v1:${packet.join(',')}:${ordinal}\n`,'ascii').digest('hex');
 console.log(JSON.stringify({i,rank,packet,length,ordinal,id}));
}
