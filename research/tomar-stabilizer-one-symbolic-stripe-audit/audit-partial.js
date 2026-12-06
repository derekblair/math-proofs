'use strict';
const fs=require('node:fs');
const {chartSetup}=require('../project');
const {canonicalPlanes}=require('./planes');
const {survives,divs}=require('./partial');
const {literalSurvives}=require("./literal");
const samples=fs.readFileSync('MANIFEST.log','utf8').trim().split('\n').map(JSON.parse);
const old=Object.fromEntries([0,1,2,3].flatMap(i=>fs.readFileSync(`RUN${i}.log`,'utf8').trim().split('\n').map(JSON.parse)).map(x=>[x.id,x]));
const step=Number(process.argv[2]||16);
let raw=0,seen=0,negative=0,tests=0,nodes=0,oldProjection=0,oldPositive=0;
const cache=new Map(),hist={};
for(const s of samples)if(s.i%step===Math.floor(step/2)){
 const W=chartSetup(s.packet,-1,s.ordinal).states;
 let fail=false;seen++;
 for(const [i,drop] of divs.entries()){
  const K=canonicalPlanes(W.map(({L},j)=>drop.includes(j)?[]:L)).key;
  if(!cache.has(K)){const d=survives(W,i), a=literalSurvives(W,i); if(a.sat!==d.sat)throw Error("independent partial disagree");cache.set(K,d); tests+=d.tests;nodes+=d.nodes;}
  raw++;
  if(!cache.get(K).sat){fail=true;hist[i]=(hist[i]||0)+1;break;}
 }
 if(fail&&old[s.id].ext>0)throw Error('unsound partial reject');
 if(fail){negative++;if(old[s.id].pre)oldProjection++;}
 if(old[s.id].ext>0)oldPositive++;
}
console.log(JSON.stringify({seen,negative,oldProjection,oldPositive,raw,unique:cache.size,tests,nodes,hist,cpu:process.cpuUsage()}));
