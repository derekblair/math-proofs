'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs');
const edges=[[0,1],[0,2],[1,2]];
const word=(x)=>[x[0],...[x[1],x[2]].sort()].join('');
const labels={
 empty:[],same:[[0,1]],different:[[0,2]],pathHighCenter:[[0,2],[1,2]],pathLowCenter:[[0,1],[0,2]],triangle:[[0,1],[0,2],[1,2]]
};
const key=(x)=>word(x.map(z=>Number(z>0)));
const d=new Map(Object.entries(labels).map(([s,V])=>[key(edges.map(e=>Number(V.some(v=>v.join()==e.join())))),s]));
const R=new Map(Object.keys(labels).map(f=>[f,new Set()]));
for(let i=0;i<4**3;i++){
 const x=edges.map((_,j)=>i>>(2*j)&3);R.get(d.get(key(x))).add(word(x));
}
assert.deepEqual([...R.values()].map(s=>s.size),[1,3,3,6,9,18]);
const S=new Map(Object.keys(labels).map(f=>[f,new Set()]));
const log=fs.readFileSync(0,'utf8');
for(const m of log.matchAll(/^(\w+) statuses (\d*) packet mode 0 raw /gm)){
 const [_,f,code]=m,a=[0,0,0]; assert.equal(code.length,labels[f].length);
 labels[f].forEach((e,i)=>{a[edges.findIndex(v=>v.join()===e.join())]=Number(code[i])-1;});
 const w=word(a);assert(!S.get(f).has(w));S.get(f).add(w);
}
for(const [f,V] of S){
 assert.deepEqual([...V].sort(),[...R.get(f)].sort());
 assert(log.includes('PASS scoped packet and typed completion replay '+f+'\n'));
 for(let mode=0;mode<=1;mode++){
  assert.equal(log.split('\n').filter(s=>s.startsWith(f+' statuses ')&&s.includes(' completion mode '+mode+' ')).length,V.size);
  assert.equal(log.split('\n').filter(s=>s.startsWith(f+' statuses ')&&s.includes(' packet mode '+mode+' ')).length,V.size);
 }
}
for(const l of log.split('\n'))if(l.includes(' completion mode ')){
 const q=JSON.parse(l.slice(l.indexOf('{')));assert.equal(q.cap,0);assert.equal(q.whole,0);assert(q.max<=26);
}
console.log('PASS exhaustive 40 degree-colored internal edge status orbits');
