'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const args=process.argv.slice(2);assert.equal(args.length,6);
const body=args.map(path=>fs.readFileSync(path,'utf8'));
const all=[];
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)all.push(''+i+j+k);
function per(data){
 const rows=new Map();
 for(const line of data.split('\n')){
  let m=line.match(/^sketch (\d{3}) ([01]) (\d+) (\d+)$/);
  if(m){const R=rows.get(m[1])||{};assert.equal(R['s'+m[2]],undefined,m[1]);R['s'+m[2]]=m.slice(3).map(Number);rows.set(m[1],R);continue;}
  m=line.match(/^9-10-11 statuses (\d{3}) packet mode ([01]) raw (\d+) .* unique (\d+) sha256 ([a-f0-9]{64})$/);
  if(m){const R=rows.get(m[1]);assert(R,m[1]);assert.equal(R['p'+m[2]],undefined);R['p'+m[2]]=[+m[3],+m[4],m[5]];continue;}
  m=line.match(/^9-10-11 statuses (\d{3}) fixed-exception signed-isomorphism reps (\d+)$/);
  if(m){const R=rows.get(m[1]);assert(R,m[1]);assert.equal(R.reps,undefined);R.reps=+m[2];continue;}
  m=line.match(/^9-10-11 statuses (\d{3}) completion mode ([01]) (\{.*\})$/);
  if(m){const R=rows.get(m[1]);assert(R,m[1]);assert.equal(R['c'+m[2]],undefined);R['c'+m[2]]=JSON.parse(m[3]);}
 }
 assert(rows.size>0);
 for(const [K,R] of rows){
  assert(all.includes(K));assert.deepEqual(R.s0,R.s1,K);assert(R.p0);assert.deepEqual(R.p0,R.p1,K);
  assert(Number.isInteger(R.reps)&&R.reps>=0);assert(R.c0&&R.c1,K);
  for(const c of [R.c0,R.c1]){
   assert.equal(c.cap,0,K);assert.equal(c.whole,0,K);assert(c.nodes>=R.reps,K);
   assert(c.max>=0&&c.max<=29,K);
  }
 }
 for(const mode of [0,1])assert(data.includes('Fano flag positive signed typed-completion passes mode '+mode));
 assert(data.includes('PASS scoped packet and typed completion replay 9-10-11'));
 return rows;
}
const census=per(body[0]);assert.deepEqual([...census.keys()].sort(),all.slice().sort());
const charts=[...census].filter(([_,r])=>r.s0[1]>0);
const passed=new Set(census.keys());for(const [w] of charts)assert(passed.delete(w));
const counts={raw:[...census.values()].reduce((q,r)=>q+r.p0[0],0),charts:charts.reduce((q,[_,r])=>q+r.s0[1],0),chartWords:charts.length,skipped:census.size-charts.length,typed:0,signed:0,reps:0,nodes:[0,0],max:0};
for(let i=1;i<body.length;i++)for(const [w,r] of per(body[i])){
 assert(!passed.has(w));passed.add(w);assert.equal(r.p0[0],census.get(w).p0[0],w);
 counts.typed++;counts.signed+=r.p0[1];counts.reps+=r.reps;
 counts.nodes[0]+=r.c0.nodes;counts.nodes[1]+=r.c1.nodes;counts.max=Math.max(counts.max,r.c0.max,r.c1.max);
}
assert.deepEqual([...passed].sort(),all.slice().sort());assert.equal(counts.raw,15503);assert.equal(counts.charts,3460);
assert.equal(counts.chartWords,26);assert.equal(counts.skipped,38);assert.equal(counts.typed,26);
console.log('PASS exact 64-word cross-packet union',JSON.stringify(counts));
