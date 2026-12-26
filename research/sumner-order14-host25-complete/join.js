'use strict';
const fs=require('node:fs'),z=require('node:zlib'),assert=require('node:assert/strict');
const a=[0,1].map(i=>require('./REPLAY'+i+'.json')), first=[0,1160353], last=[1160353,2320706];
const eq=(u,v)=>assert.deepStrictEqual(u,v);
eq(a[0].pop,a[1].pop);eq(a[0].pop.strict,2320706);
eq(a[0].pop.raw,4526055);eq(a[0].pop.above,1031511);
for(let i=0;i<2;i++){
 const t=a[i];eq([t.shard,t.start,t.end],[i,first[i],last[i]]);
 let p=t.start,B=0,U=0,F=0,C=0,M=[];
 for(const b of t.blocks){
  eq(b.start,p);p=Math.min(p+50000,t.end);eq(b.stop,p);
  eq(b.baseline+b.attempted,b.stop-b.start);eq(b.added+b.miss.length,b.attempted);
  B+=b.baseline;U+=b.attempted;F+=b.added;C+=b.checked;M.push(...b.miss);
 }
 eq(p,t.end);eq([B,U,F,C,M],[t.baseline,t.attempted,t.added,t.checked,t.residual]);
}
const sum=k=>a.reduce((s,t)=>s+t[k],0);
eq([sum('baseline'),sum('attempted'),sum('added'),sum('checked')],[2173552,147154,147132,1012198]);
const R=a.flatMap(t=>t.residual), digest=require('node:crypto').createHash('sha256');
R.forEach(t=>digest.update(JSON.stringify(t)+'\n'));
const lines=fs.readFileSync('FEEDBACK.log','utf8').trim().split('\n');eq(lines.length,3);
function row(i,s){assert(lines[i].startsWith(s+' '));return JSON.parse(lines[i].slice(s.length+1))}
eq(row(0,'D2ROSTER'),{n:22,fixed:147132,digest:digest.digest('hex')});
const h6=row(1,'FEEDBACK6'),h7=row(2,'FEEDBACK7');
eq([h6.input,h6.added,h6.checked,h6.extra.items,h7.checked],[22,19,1415,3,4029]);
const pending=JSON.parse(z.gunzipSync(Buffer.from(h6.extra.base64,'base64')));
eq(h7.scanned,pending.map(t=>t[0]));eq(h7.untested,[]);eq(h7.cert.map(t=>t[0]),h7.scanned);
assert(h7.cert.every(([,t])=>t.h===7&&t.L===0&&t.R===18&&t.models===1343&&t.checked===1343));
const keys=R.map(t=>t[0]);eq(new Set(keys).size,22);
eq([...h6.pass,...h7.scanned].sort((x,y)=>x-y),keys.sort((x,y)=>x-y));
const strict2=sum('baseline')+sum('added')+h6.added+h7.cert.length;eq(strict2,2320706);
const counts=[1775626,strict2,934541,269381];
eq(counts.reduce((s,t)=>s+t,0)+1,5300255);
console.log(JSON.stringify({strict2,cohortCountsAt25:counts,totalAt25:5300254,knownObstructions:1,unclassified:0}));
