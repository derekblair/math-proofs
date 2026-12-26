"use strict";
const assert=require("node:assert/strict");
const choose2=n=>n*(n-1)/2;
function turan(n,s) {
  const b=Math.floor(n/s), r=n%s;
  return (s-r)*choose2(b)+r*choose2(b+1);
}
let rows=0;
for(let s=3;s<=1000;++s) {
  const n=3*s+3, em=n+6;
  assert.equal(turan(n,s),em);
  for(let t=1;t<=4;++t) assert(turan(n-t,s-1)>=3*(n-t)-6*(s-1));
  for(let e of [em,em+1]) assert(n*n>(s-1)*(n+2*e));
  assert.equal(3*(s-3)+3*14,n+30);
  ++rows;
}
console.log("exact Turan lower and constructive upper arithmetic;",rows,"parameter rows");

function cliqueEdges(verts) {
  return verts.flatMap((v,i)=>verts.slice(i+1).map(w=>[v,w]));
}
const range=(start,c)=>Array.from({length:c},(_,i)=>start+i);
const cls=[[4,5,6,7],[8,9,10,11]];
const outside=cls.flatMap(cliqueEdges);
const inside=cliqueEdges([0,1,2,3]);
function alpha(n,edges){
  const ms=edges.map(([x,y])=>(1<<x)|(1<<y));
  let a=0;
  for(let x=0;x<1<<n;++x){
    if(!ms.every(m=>(m&x)!==m))continue;
    let b=0;for(let y=x;y;y&=y-1)++b;
    a=Math.max(a,b);
  }
  return a;
}
function iso4(q,edges) {
  return !edges.some(([x,y])=>q.includes(x)!==q.includes(y));
}
let near=0,holes=0;
for(const [a,b] of inside) {
  const ne=inside.filter(([x,y])=>x!==a||y!==b);
  for(const x of range(4,8)) for(const y of range(4,8)) {
    const edges=[...ne,...outside,[a,x],[b,y]];
    assert.equal(edges.length,19);
    assert(alpha(12,edges)>=4);
    ++holes;
  }
}
for(let x=0;x<4;++x) for(const y of range(4,8)) {
  const es=[...inside,...outside,[x,y]];
  assert.equal(alpha(12,es),3);
  assert(cls.some(q=>iso4(q,es)));
  ++near;
}
const Qs=[range(3,4),range(7,4),range(11,4)];
const eQ=Qs.flatMap(cliqueEdges);
let d2=0;
for(let u=1;u<3;++u) for(const x of range(3,12)) for(let v=1;v<3;++v) for(const y of range(3,12)) {
  if(u===v&&x===y) continue;
  const es=[...eQ,[0,1],[0,2],[u,x],[v,y]];
  assert(Qs.some(q=>iso4(q,es)));
  ++d2;
}
console.log("near-minimum graph controls;",holes,"missing-edge degree-three continuations;",near,"full-neighborhood continuations;",d2,"degree-two continuations");

let flips=0;
const S=[[0,1,2,3],[4,5,6,7],[8,9,10,11]];
const E=S.flatMap(cliqueEdges);
for(const e of E) for(const a of range(0,12)) for(let b=a+1;b<12;++b) {
  const es=E.filter(z=>z!==e);
  if(E.some(([x,y])=>x===a&&y===b))continue;
  es.push([a,b]);
  assert(alpha(12,es)>=4);
  ++flips;
}
console.log("all distinct single-edge replacements at K4+K4+K4;",flips,"strict independence increases");

// One uncharged non-singleton paid edge really can lie in a tree
// for a surviving slot. Root pair01 -> alias01 is paid: the x=0
// tree charge is on pair02 -> terminal0, not this alias edge.
// Its destination has both slots {0,1}; retire slot1. Alias01
// remains in x=0's selected exact tree, but is its blocked free
// path top. This is the regression requiring the corrected proof.
const edges0=[
    [0,3,1],[3,4,0],[3,5,0],
    [1,4,1],[1,6,0],
    [2,5,1],[2,6,1]
];
const cap=Array(7).fill(0);
for(let i=6;i>=0;--i) {
  if(i>=4)cap[i]|=1<<(i-4);
  for(const [a,b] of edges0)if(a===i)cap[i]|=cap[b];
}
assert.deepEqual(cap,[3,5,6,3,1,2,4]);
const Tree0=[edges0[0],edges0[1],edges0[3]];
const freeComponentTop=3;
assert(Tree0.some(([a,b,p])=>a===0&&b===freeComponentTop&&p===1));
assert.equal(cap[freeComponentTop]&2,2);
assert(cap[4]&1);
assert(!Tree0.some(([,b,p])=>b===freeComponentTop&&p===0));
console.log("anchor regression; spare pair-destination in surviving x-tree verified");
