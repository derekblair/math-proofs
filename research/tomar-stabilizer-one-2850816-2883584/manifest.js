'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const {directTrivialCharts}=require('./project');
const N=3095136,n=Number(process.argv[2]||4096);
const range=process.argv[2]==='--range';
const start=range?Number(process.argv[3]):0, stop=range?Number(process.argv[4]):n;
if(!Number.isInteger(start)||!Number.isInteger(stop)||start<0||stop>N||start>=stop)
 throw Error('bad rank range');
if(!range&&(n<=0||n>N||!Number.isInteger(n)))throw Error('sample size');
const records=fs.readFileSync('MASTER.log','utf8').split('\n').filter(line=>line.startsWith('{"packet"')).map(JSON.parse);
if(records.length!==223510||records.some(r=>r.automorphism!==1||r.n*4!==r.literal)||
 records.reduce((s,r)=>s+r.n,0)!==N||new Set(records.map(r=>r.packet.join(','))).size!==records.length)
 throw Error('scope mismatch');
let j=0,base=0,cache;
for(let i=start;i<stop;i++){
 const rank=range?i:Math.floor((2*i+1)*N/(2*n));
 while(rank>=base+records[j].n){base+=records[j++].n;cache=undefined;}
 const {packet,n:length}=records[j];
 cache??=directTrivialCharts(packet);
 if(cache.length!==length)throw Error('chart count mismatch');
 const ordinal=cache[rank-base];
 const id=crypto.createHash('sha256').update(`tomar-trivial-v1:${packet.join(',')}:${ordinal}\n`,'ascii').digest('hex');
 console.log(JSON.stringify({i,rank,packet,length,ordinal,id}));
}
