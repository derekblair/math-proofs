"use strict";
const assert = require("node:assert/strict");
const pop = Array.from({length:4096},(_,v)=>v.toString(2).split("1").length-1);
const C=Array.from({length:4096},(_,i)=>4095-i).filter(x=>pop[x]===6).slice(0,512);
const base=(ids,prefix,parent,bit,refs,routes)=>{
  const I=ids.reduce((z,i)=>z&C[i],4095);
  for(let a=0;a<12;a++)if((I&~parent)&(1<<a))refs.push([a,prefix]);
  if(ids.length===1){routes.set(ids[0],C[ids[0]].toString(2).padStart(12,"0"));return;}
  for(let b=0;b<2;b++){
    const q=ids.filter(i=>((C[i]>>bit)&1)===b);
    if(q.length)base(q,prefix+b,I,bit-1,refs,routes);
  }
};
const original=[],O=new Map();
base(C.map((_,i)=>i),"",0,11,original,O);
const x=C.map((v,i)=>({v,h:0,n:1,i}));
while(x.length>1){
  let I=-1,J=-1,score=-Infinity;
  for(let i=0;i<x.length;i++)for(let j=0;j<i;j++){
    const h=Math.max(x[i].h,x[j].h)+1;
    if(h>12)continue;
    const q=1000000*pop[x[i].v&x[j].v]-10000*h-x[i].n-x[j].n;
    if(q>score){I=i;J=j;score=q;}
  }
  assert.ok(I>=0);
  const a=x[I],b=x[J],t={v:a.v&b.v,h:Math.max(a.h,b.h)+1,n:a.n+b.n,children:[a,b]};
  x.splice(I,1);x.splice(J,1);x.push(t);
}
const rows=[],R=new Map();
const walk=(t,p,par)=>{
  for(let a=0;a<12;a++)if((t.v&~par)&(1<<a))rows.push([a,p]);
  if(t.children)t.children.forEach((b,i)=>walk(b,p+i,t.v));
  else R.set(t.i,p);
};
walk(x[0],"",0);
let routes=0;
for(const [refs,paths] of [[original,O],[rows,R]])for(let i=0;i<C.length;i++)for(let a=0;a<12;a++){
  const match=refs.filter(([u,p])=>a===u&&paths.get(i).startsWith(p));
  assert.equal(match.length,(C[i]>>a)&1);
  routes++;
}
assert.deepEqual([original.length,rows.length,x[0].h],[866,820,11]);
const small=[3,5,6,9,10,12];
let states=0,trans=0,elig=0;
const erase=L=>Array.from({length:3},(_,j)=>small.reduce((q,c,i)=>q|(L[i]>j?c:0),0));
const counts=b=>Array.from({length:4},(_,a)=>b.filter(m=>m&(1<<a)).length);
for(let u=0;u<4096;u++){
  const L=small.map((_,i)=>(u>>(2*i))&3), E=erase(L), p=counts(E);
  for(let j=0;j<3;j++)for(let a=0;a<4;a++)assert.equal(j<p[a],!!(E[j]&(1<<a)));
  for(let i=0;i<small.length;i++){
    if(L[i]<3){
      const j=L[i], n=p.slice(), ll=L.slice();
      for(let a=0;a<4;a++)if(small[i]&(1<<a)){assert.ok(n[a]>=j);if(n[a]===j)n[a]++;}
      ll[i]++;assert.deepEqual(n,counts(erase(ll)));trans++;
    }
    for(let j=0;j<3;j++){
      const want=!(small[i]&~E[j]);
      const got=p.every((q,a)=>!(small[i]&(1<<a))||q>j);
      assert.equal(got,want);elig++;
    }
  }
  states++;
}
const r=31,s=12,seed=32, bytes=k=>k*r*seed;
assert.equal(bytes(866),859072); assert.equal(bytes(820),813440);
assert.equal(bytes(820)+2272+512*32,832096);
assert.equal(bytes(866)+2272+512*32,877728);
assert.deepEqual([1,4,8,31].map(L=>s*Math.ceil(r/L)*seed),[11904,3072,1536,384]);
for(let L=1;L<=r;L++)for(let c=0;c<r;c++){
  const b=[c], wanted=Math.ceil(r/L);
  for(let t=0;t<r;t+=L)if(t>c)b.push(t);
  assert.ok(b.length<=wanted);
  for(let j=c;j<r;j++)assert.ok(j-Math.max(...b.filter(x=>x<=j))+1<=L);
}
assert.equal(r*Math.ceil(Math.log2(820*r))*64,29760);
console.log("PASS: "+routes+" routes; "+states+" states; "+trans+" legal transitions; "+elig+" freshness predicates");
console.log("PASS: 866 original / 820 greedy references per bank; greedy depth 11");
console.log("PASS: 859072 / 813440 table bytes; checkpoint seeds 11904 / 3072 / 1536 / 384 bytes");
