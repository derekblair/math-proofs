'use strict';
const fs=require('node:fs'),{columns,boundaryPlan,opposite}=require('./solver');
const {solve,compatible}=require('./coupled');
const A=fs.readFileSync(process.argv[2],'utf8').trimEnd().split('\n').map(JSON.parse);
const B=fs.readFileSync(process.argv[3],'utf8').trimEnd().split('\n').map(JSON.parse);
const offset=Number(process.argv[4]);
if(compatible([15n],[51n])||!compatible([15n],[15n])||compatible([15n,240n],[15n,240n]))throw Error('cross compat');
for(const q of B)if(q.status==='exterior'){
 const z=A[q.i-offset], m=columns(z);
 const old=opposite(z,q.lines), neu=solve(z,q.lines);
 if(old.status!==neu.status||JSON.stringify(old.counts)!==JSON.stringify(neu.counts))throw Error('cover-domain disagreement');
 const by=JSON.stringify;
 const lineIDs=new Set(q.lines.map(l=>by(l)));
 const av=Uint8Array.from(m.data,r=>Number(lineIDs.has(by(r))));
 if(av.reduce((a,b)=>a+b,0)!==56)throw Error('bad literal check');
 const proj=boundaryPlan(z,m.data).active(av,[]);
 const pos=new Map(m.data.map((r,i)=>[by(r),i]));
 const branches=[];
 if(process.env.TOMAR_PREFIX==='1')for(const n of [36,40,44,48,52]){
  const seq=q.lines.slice(0,n).map(r=>pos.get(by(r))), used=new Set(seq.flatMap(i=>m.R[i]));
  if(used.size!==6*n)throw Error('bad partial prefix');
  const a=Uint8Array.from(m.R,r=>Number(r.every(j=>!used.has(j))));
  const available=m.data.filter((_,i)=>a[i]||seq.includes(i));
  const u=solve(z,available), v=opposite(z,available), relax=boundaryPlan(z,m.data).active(a,seq);
  if(u.status==='no-opposite-cover'&&v.status!=='budget'&&(v.status!=='no-opposite-cover'||by(u.counts)!==by(v.counts)))throw Error('partial independent guard disagreement');
  branches.push({selected:n,available:available.length,boundary:relax.ok,relaxedStatus:v.status,coupledStatus:u.status,counts:u.counts});
 }
 console.log(JSON.stringify({i:q.i+Number(process.env.TOMAR_INDEX??0),boundary:proj,coupled:neu,old,branches}));
}
