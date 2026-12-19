'use strict';
const assert=require('node:assert/strict');
const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function perm(a){
 return a.length?a.flatMap(x=>perm(a.filter(y=>y!==x)).map(p=>[x,...p])):[[]];
}
const idx=(a,b)=>E.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
const P=perm([0,1,2,3]).map(v=>E.map(([a,b])=>idx(v[a],v[b])));
assert.equal(P.length,24);
const labels={
 '0/0000':'empty','1/0011':'edge','2/0112':'p3','2/1111':'matching',
 '3/0222':'triangle','3/1113':'star','3/1122':'p4',
 '4/1223':'paw','4/2222':'c4','5/2233':'diamond'
};
const rows=new Map();let total=0,dense=0;
for(let w=0;w<4**6;w++){
 const a=E.map((_,i)=>w>>>(2*i)&3), degrees=[0,0,0,0];let edge=0;
 a.forEach((k,i)=>{if(k){edge++;for(const v of E[i])degrees[v]++;}});
 if(edge===6)continue;
 const key=edge+'/'+degrees.sort().join(''),label=labels[key];assert(label);
 const r=rows.get(label)||{n:0,canon:new Set(),unt:new Set()};
 if(!rows.has(label))rows.set(label,r);
 r.n++;r.canon.add(P.map(p=>p.map(i=>a[i]).join('')).sort()[0]);
 r.unt.add(P.map(p=>p.map(i=>Number(a[i]>0)).join('')).sort()[0]);
 total++;dense+=edge>=3;
}
const expected={empty:1,edge:3,p3:6,matching:6,triangle:10,star:10,p4:18,paw:54,c4:21,diamond:81};
let orbitTotal=0;
for(const name of Object.keys(expected)){
 const r=rows.get(name);assert.equal(r.unt.size,1);assert.equal(r.canon.size,expected[name]);
 orbitTotal+=r.canon.size;console.log(name,r.n,r.canon.size);
}
assert.equal(total,3367);assert.equal(dense,3213);assert.equal(orbitTotal,210);
console.log('PASS all 10 untyped and 210 edge-code assignments up to isomorphism; 194 dense orbits');

if(require('node:process').argv.includes('--replay')||require('node:process').env.CHECK_REPLAY==='1'){
 const fam={
  single:[[0,1]],p3:[[0,1],[1,2]],twoIndependent:[[0,1],[2,3]],
  star:[[0,1],[0,2],[0,3]],triangle:[[0,1],[1,2],[0,2]],
  p4:[[0,1],[1,2],[2,3]],c4:[[0,1],[1,2],[2,3],[0,3]],
  paw:[[0,1],[1,2],[0,2],[0,3]],diamond:[[0,1],[0,2],[0,3],[1,2],[1,3]]
 };
 const log=require('node:fs').readFileSync(0,'utf8');
 const seen=new Map(Object.keys(fam).map(f=>[f,new Set()]));
 for(const m of log.matchAll(/^(single|p3|twoIndependent|star|triangle|p4|c4|paw|diamond) statuses (\d+) packet mode 0 raw /gm)){
  const [_,f,code]=m,a=Array(6).fill(0);assert.equal(code.length,fam[f].length);
  fam[f].forEach(([x,y],i)=>{a[idx(x,y)]=Number(code[i])-1;});
  const c=P.map(p=>p.map(i=>a[i]).join('')).sort()[0], R=seen.get(f);
  assert(!R.has(c));R.add(c);
 }
 for(const [f,V] of seen){
  assert.deepEqual([...V].sort(),[...rows.get(f==="single"?"edge":f==="twoIndependent"?"matching":f).canon].sort());
  assert(log.includes('PASS scoped packet and typed completion replay '+f+'\n'));
  for(let mode=0;mode<=1;mode++){
   assert.equal(log.split('\n').filter(s=>s.startsWith(f+' statuses ')&&s.includes(' completion mode '+mode+' ')).length,expected[f==="single"?"edge":f==="twoIndependent"?"matching":f]);
   assert.equal(log.split('\n').filter(s=>s.startsWith(f+' statuses ')&&s.includes(' packet mode '+mode+' ')).length,expected[f==="single"?"edge":f==="twoIndependent"?"matching":f]);
  }
 }
 for(const l of log.split('\n'))if(l.includes(' completion mode ')){
  const q=JSON.parse(l.slice(l.indexOf('{')));assert.equal(q.cap,0);assert.equal(q.whole,l.startsWith('twoIndependent statuses 44 ')?16:0);assert(q.max<=23);
 }
 console.log('PASS every nonempty status word and both completion-mode counts match exact independent roster');
}
