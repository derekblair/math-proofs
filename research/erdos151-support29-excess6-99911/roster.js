'use strict';
const A=require('node:assert/strict');
const log=require('node:fs').readFileSync(0,'utf8');
const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],S=new Set(),d=[9,9,9,11];
function all(p){
 if(p.length===4)return [p];
 return d.flatMap((x,i)=>x!==d[p.length]||p.includes(i)?[]:all(p.concat(i)));
}
const perms=all([]);
A.equal(perms.length,6);
for(let w=0;w<64;w++){
 const b=E.map((_,i)=>w>>i&1);
 const list=perms.map(p=>E.map(([i,j])=>b[E.findIndex(([k,l])=>Math.min(p[i],p[j])===k&&Math.max(p[i],p[j])===l)]).join(''));
 S.add(list.sort()[0]);
}
A.equal(S.size,20);
for(let o=0;o<2;o++){
 const lines=[...log.matchAll(new RegExp('^9-9-9-11 statuses ([01]{6}) packet mode '+o+' raw (\\d+) .* unique (\\d+) sha256 ','gm'))];
 A.equal(lines.length,20);A.deepEqual(lines.map(l=>l[1]).sort(),[...S].sort());
 A.equal(lines.reduce((a,l)=>a+Number(l[2]),0),4884);
 A.equal(lines.reduce((a,l)=>a+Number(l[3]),0),213);
 const complete=[...log.matchAll(new RegExp('^9-9-9-11 statuses ([01]{6}) completion mode '+o+' (.+)$','gm'))];
 A.equal(complete.length,20);A.deepEqual(complete.map(l=>l[1]).sort(),[...S].sort());
 const q=complete.map(l=>JSON.parse(l[2]));
 A.equal(q.reduce((a,b)=>a+b.nodes,0),[4455,4460][o]);A.equal(Math.max(...q.map(a=>a.max)),[19,18][o]);
 A(q.every(a=>a.cap===0&&a.whole===0));
}
A.equal([...log.matchAll(/^9-9-9-11 statuses [01]{6} fixed-exception signed-isomorphism reps (\d+)$/gm)].reduce((a,b)=>a+Number(b[1]),0),105);
A(log.includes('PASS scoped packet and typed completion replay 9-9-9-11\n'));
console.log('PASS independently matched all 20 high-edge words, both modes, and 213 signed words / 105 typed representatives');
