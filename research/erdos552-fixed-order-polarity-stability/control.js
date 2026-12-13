'use strict';
const assert=require('node:assert/strict');
const stats={integerRegimes:0,helperVectors:0,triples:0,quadruples:0};
for (const C of [1,2,3,5,8,13]) for(const q of [200,402,800,1200,2600]) {
 const k=2*C;
 for(let T=4*C+4;T<=q;T++) {
  for(let e=1;e<=Math.floor(C*q/T);e++) {
   const total=q-5-2*e;
   if(T<=q/2){
    assert.ok(total>=q/2);
    if(e<=k) assert.ok(total>=T);
    else assert.ok(k*total>=T*e);
   }else {
    assert.ok(e<=k);
    assert.ok(total>=T-(5+2*k));
   }
   stats.integerRegimes++;
   if(e<=30&&(q+T+e)%19===0){
    const w=Array.from({length:e},(_,i)=>((i*17+T*13)%101)-50);
    w[e-1]+=total-w.reduce((a,b)=>a+b,0);
    w.sort((a,b)=>b-a);
    const gain=w.slice(0,k).reduce((a,b)=>a+b,0);
    assert.ok(gain>=T-(T<=q/2?0:5+2*k));
    stats.helperVectors++;
   }
  }
 }
}
for(const [q,poly] of [[4,7],[8,11]]) {
 function mul(x,y){let z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&q)x^=poly;}return z;}
 const P=[];
 for(let x=0;x<q;x++)for(let y=0;y<q;y++)P.push([1,x,y]);
 for(let y=0;y<q;y++)P.push([0,1,y]);
 P.push([0,0,1]);
 const dot=(x,y)=>mul(x[0],y[0])^mul(x[1],y[1])^mul(x[2],y[2]);
 const abs=P.map(p=>dot(p,p)===0);
 const A=P.map((p,i)=>Uint8Array.from(P,(x,j)=>Number(i!==j&&dot(p,x)===0)));
 const absCounts=P.map(p=>P.filter((x,i)=>abs[i]&&dot(p,x)===0).length);
 assert.ok(absCounts.every(c=>c===1||c===q+1));
 const nucleus=absCounts.indexOf(q+1);
 assert.equal(absCounts.lastIndexOf(q+1),nucleus);
 for(const r of [3,4]){
  let max=-Infinity,equalities=0,sets=0;
  const walk=(chosen,i,score)=>{
   if(chosen.length===r){
    const isGeometric=chosen.includes(nucleus)&&chosen.filter(v=>abs[v]).length===r-1;
    assert.equal(score===r-2,isGeometric);
    assert.ok(score<=r-2);
    max=Math.max(max,score); equalities+=Number(isGeometric); sets++;return;
   }
   for(let j=i;j<P.length;j++)
    walk([...chosen,j],j+1,score+chosen.reduce((s,v)=>s+A[v][j],0)-Number(!abs[j]));
  };
  walk([],0,0);
  assert.equal(max,r-2);
  const expected=r===3?(q+1)*q/2:(q+1)*q*(q-1)/6;
  assert.equal(equalities,expected);
  stats[r===3?'triples':'quadruples']+=sets;
  console.log('q',q,'r',r,'subsets',sets,'max',max,'equality patterns',equalities);
 }
}
console.log(stats);
