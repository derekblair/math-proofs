'use strict';
const A=require('node:assert/strict');
const log=require('node:fs').readFileSync(0,'utf8');
const E=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)E.push([i,j]);
const ix=(a,b)=>E.findIndex(([i,j])=>i===Math.min(a,b)&&j===Math.max(a,b));
const p=v=>v.length?v.flatMap(x=>p(v.filter(y=>x!==y)).map(P=>[x,...P])):[[]];
const P=p([0,1,2,3]).map(x=>x.concat(4)).map(x=>E.map(([a,b])=>ix(x[a],x[b])));
A.equal(P.length,24);
const S=new Set();let labelled=0;
for(let b=0;b<1024;b++){
 const word=E.map((_,i)=>b>>i&1);let bad=false;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)if(word[ix(i,j)]&&word[ix(i,k)]&&word[ix(j,k)])bad=true;
 if(bad)continue;
 labelled++;S.add(P.map(p=>p.map(i=>word[i]).join('')).sort()[0]);
}
A.equal(labelled,388);A.equal(S.size,35);
const summary=[];
for(let o=0;o<2;o++){
 const a=[...log.matchAll(new RegExp('^9-9-9-9-10 statuses ([01]{10}) packet mode '+o+' raw (\\d+) .* unique (\\d+) sha256 ([a-f0-9]{64})$','gm'))];
 const b=[...log.matchAll(new RegExp('^9-9-9-9-10 statuses ([01]{10}) completion mode '+o+' (.+)$','gm'))];
 A.equal(a.length,S.size);A.equal(b.length,S.size);
 A.deepEqual(a.map(l=>l[1]).sort(),[...S].sort());
 A.deepEqual(b.map(l=>l[1]).sort(),[...S].sort());
 const x=a.map(l=>l.slice(1));if(o===0)summary.push(x);else A.deepEqual(x,summary[0]);
 const q=b.map(l=>JSON.parse(l[2]));
 console.log('mode',o,'high skeletons',x.reduce((a,b)=>a+Number(b[1]),0),'signed words',x.reduce((a,b)=>a+Number(b[2]),0),
  'nodes',q.reduce((a,b)=>a+b.nodes,0),'width',Math.max(...q.map(a=>a.max)),
  'cap prunes',q.reduce((a,b)=>a+b.cap,0),'closed smaller',q.reduce((a,b)=>a+b.whole,0));
}
const iso=[...log.matchAll(/^9-9-9-9-10 statuses ([01]{10}) degree-preserving signed-isomorphism reps (\d+)$/gm)];
A.deepEqual(iso.map(a=>a[1]).sort(),[...S].sort());
console.log('signed isomorphism representatives',iso.reduce((a,b)=>a+Number(b[2]),0));
A(log.includes('PASS scoped packet and typed completion replay 9-9-9-9-10\n'));
A(log.includes('Fano flag positive signed typed-completion passes mode 0\n'));
A(log.includes('Fano flag positive signed typed-completion passes mode 1\n'));
console.log('PASS independently matched 388 labelled triangle-free high masks and all 35 degree-preserving projected orbits');
