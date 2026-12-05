'use strict';
const {readFileSync}=require('node:fs'), {deepEqual, equal}=require('node:assert/strict');
const roster=new Map(readFileSync('ROSTER.log','utf8').trim().split('\n').map(s=>s.split(' ').map(Number)));
for(const f of process.argv.slice(2).map(Number)){
 const text=readFileSync('logs/'+f+(f===32?'-full':'-low')+'.log','utf8');
 const raw=[...text.matchAll(/^(\d+) statuses (\d+) completion mode ([01]) (\{.*\})$/gm)];
 const states=[new Set(),new Set()];
 equal(raw.length,2*(f===32?3:roster.get(f)));
 for(const [,family,status,mode,record] of raw){
  equal(Number(family),f);
  if(f!==32)equal(status.at(-1),'2');
  equal(states[mode].has(status),false);
  states[mode].add(status);
  const {cap,whole}=JSON.parse(record); equal(cap,0);equal(whole,0);
 }
 deepEqual(states[0],states[1]);
}
