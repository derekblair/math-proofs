'use strict';
const A=require('node:assert/strict');
const log=require('node:fs').readFileSync(0,'utf8');
const E=[[0,1],[0,2],[1,2]],d=[9,9,12],S=new Set();
const perms=[];
for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++){
 const p=[x,y,z];if(new Set(p).size===3&&p.every((v,i)=>d[i]===d[v]))perms.push(p);
}
A.equal(perms.length,2);
for(let x=0;x<4;x++)for(let y=0;y<4;y++)for(let z=0;z<4;z++){
 const r=[x,y,z],words=perms.map(p=>E.map(([a,b])=>r[E.findIndex(([c,e])=>Math.min(p[a],p[b])===c&&Math.max(p[a],p[b])===e)]).join(''));
 S.add(words.sort()[0]);
}
A.equal(S.size,40);
for(let o=0;o<2;o++){
 const lines=[...log.matchAll(new RegExp('^9-9-12 statuses (\\d{3}) packet mode '+o+' raw (\\d+) .* unique (\\d+) sha256 ','gm'))];
 A.equal(lines.length,40);A.deepEqual(lines.map(l=>l[1]).sort(),[...S].sort());
 A.equal(lines.reduce((a,l)=>a+Number(l[2]),0),4818);
 A.deepEqual(lines.filter(l=>Number(l[3])).map(l=>[l[1],Number(l[3])]),[['303',7]]);
 const complete=[...log.matchAll(new RegExp('^9-9-12 statuses (\\d{3}) completion mode '+o+' (.+)$','gm'))];
 A.equal(complete.length,40);A.deepEqual(complete.map(l=>l[1]).sort(),[...S].sort());
 A.deepEqual(complete.filter(l=>JSON.parse(l[2]).nodes>0).map(l=>[l[1],JSON.parse(l[2])]),
  [['303',{nodes:3,max:8,cap:0,whole:0}]]);
}
A(log.includes('PASS scoped packet and typed completion replay 9-9-12\n'));
console.log('PASS independently matched all 40 typed exception words, both modes, and 7 signed words / 3 typed representatives');
