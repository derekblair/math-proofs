"use strict";
const assert=require("node:assert/strict");
const size=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
const sub=(x,y)=>(x&y)===x;
const stats={families:0,members:0,blocks:0,orderedIntersections:0,rankTwoFiberChecks:0};
function test(n,G){
  const all=[...G].sort((a,b)=>a-b),U=(1<<n)-1;
  const r=new Map();
  for(const X of all){
    let d=0;
    for(const Y of all){if(Y>=X)break;if(sub(Y,X))d=Math.max(d,r.get(Y)+1);}
    r.set(X,d);
  }
  if(Math.max(...r.values())>3)return;
  assert(G.has(0)&&!G.has(U));
  for(const X of all)for(const Y of all)assert(G.has(X&Y));
  const labels=Array.from({length:n},(_,i)=>1<<i),h=3+rnd(3),H=(1<<h)-1,blocks=[];
  let next=h;
  for(const x of labels){
    assert(G.has(x));
    const l=1+rnd(2);blocks.push(((1<<l)-1)<<next);next+=l;
  }
  const lift=x=>labels.reduce((u,v,j)=>u|(x&v?blocks[j]:0),H);
  const buckets=all.map(lift);
  const C=(x)=>buckets.filter(y=>sub(x,y));
  let join=0;
  for(let i=0;i<n;i++){
    const D=blocks[i],Y=H|D;
    for(let bit=1;bit<1<<next;bit<<=1) if(D&bit){
      const g=C(H|bit);
      assert.equal(g.reduce((a,b)=>a&b),Y);
      assert.equal(g.length,all.filter(X=>X&labels[i]).length);
    }
    for(let j=0;j<i;j++)assert.equal((H|blocks[i])&(H|blocks[j]),H);
  }
  for(const A of all)for(const B of all){
    join+=size(A&B);
    if(A!==B)assert(r.get(A&B)<=2);
    stats.orderedIntersections++;
  }
  const squares=labels.reduce((s,i)=>s+all.filter(A=>A&i).length**2,0);
  assert.equal(join,squares);
  let excess=0,sumSizes=0;
  const lines=all.filter(A=>r.get(A)===2);
  for(let i=0;i<lines.length;i++){
    const L=lines[i],g=all.filter(A=>sub(L,A)).length;
    assert(g<=n-size(L)+1);
    for(let j=0;j<i;j++)assert(size(L&lines[j])<=1);
    excess+=size(L)*g*g;sumSizes+=size(L);stats.rankTwoFiberChecks++;
  }
  assert(sumSizes<=n*(n-1));
  assert(join<=all.length*n+all.length**2+excess);
  stats.families++;stats.members+=all.length;stats.blocks+=n;
}
let seed=0x910cb651;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
for(let z=0;z<900;z++){
  const n=5+rnd(6),v=Array.from({length:n},(_,i)=>1<<i),U=(1<<n)-1,G=new Set([0,...v]);
  if(z%5===0){
    const s=(1<<(3+rnd(n-3)))-1;G.add(s);
    for(const x of v)if(!(s&x)&&(s|x)!==U)G.add(s|x);
  }else for(let j=0;j<35;j++){
    let x=0,k=2+rnd(2);
    while(size(x)<k)x|=v[rnd(n)];
    if(x!==U)G.add(x);
  }
  for(const x of G)for(const y of G)G.add(x&y);
  test(n,G);
}
assert(stats.families>100&&stats.rankTwoFiberChecks>0);
console.log(stats);
