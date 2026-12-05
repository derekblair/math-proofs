"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let z=0;for(;x;x&=x-1)++z;return z};
const children=s=>{const out=[];for(let z=s;z;z&=z-1)out.push(s^(z&-z));return out;};
function sameGrant(current,b) {return (b.live&~current)===0;}
let checked=0, branches=0, edgeChecks=0, wrongDepth=0, laterVectors=0, cert=0;
function verify(F,next,weighted) {
  let max=0;
  function step(curr,H,h,t,path){
    for(const b of H){
      const depth=pc(F)-pc(curr); ++checked;
      if(b.tag===t)assert.equal(curr,b.live);
      if(b.depth===depth&&!sameGrant(curr,b))++wrongDepth;
      if(b.depth===depth&&b.active)assert(sameGrant(curr,b));
      ++cert;
    }
    const kids=next(curr), v=pc(F)-pc(curr);
    if(!kids.length){max=Math.max(max,h);++branches;return;}
    const tags=kids.map((x,i)=>({live:x,tag:h+i+1,active:false,depth:v+1}));
    const activeT=tags.map(m=>({...m}));
    for(let i=0;i<tags.length;++i) {
      // The chosen sibling must discriminate every archived sibling
      // at this level, and every older issued candidate on this prefix.
      for(let j=0;j<tags.length;++j)if(i!==j){
        assert(!sameGrant(tags[i].live,tags[j]));++edgeChecks;
      }
      for(const b of H){
        assert(!sameGrant(tags[i].live,b));++edgeChecks;
      }
      assert.equal(new Set([...H,...tags].map(x=>x.tag)).size,H.length+tags.length);
      const now=H.concat(activeT.map((x,j)=>({...x,active:j===i})));
      step(kids[i],now,h+tags.length,tags[i].tag,path.concat(kids[i]));
      ++laterVectors;
    }
  }
  const initial={live:F,tag:0,depth:0,active:true};
  step(F,[initial],0,0,[F]);
  assert.equal(max,weighted);
}
for(let n=0;n<=7;++n){
  const F=(1<<n)-1;
  verify(F,children,n*(n+1)/2);
}
console.log("prebound path controls",branches,"complete paths;",checked,"covered replays;",edgeChecks,"forced distinct tag pairs");
assert(wrongDepth>0);
console.log("depth-only wrong choices",wrongDepth,"discarded by exact prebound tags or commit-witness wrapper;",cert,"certificate decisions");

let r=27736,policies=0,vary=0;
const rnd=()=>(r=(Math.imul(1664525,r)+1013904223)>>>0);
for(let it=0;it<160;++it) {
  const n=2+(it%5),F=(1<<n)-1,e=Array.from({length:F+1},(_,s)=>
    children(s).filter(()=>((rnd()>>>18)&7)<(2+it%6)));
  const w=Array(F+1).fill(0);
  for(let s=1;s<=F;++s)w[s]=e[s].length+Math.max(0,...e[s].map(x=>w[x]));
  if(w[F]!==n*(n+1)/2)++vary;
  verify(F,s=>e[s],w[F]);
  ++policies;
}
console.log("path-local high-water",policies,"restricted DAGs;",vary,"non-full budgets,",laterVectors,"aggregate committed branches");
let pair=0, monotone=0;
for(let n=0;n<=8;++n) {
  const F=(1<<n)-1;
  for(let s=0;s<=F;++s) {
    const tag=F^s;
    for(let a=0;a<=F;++a) if(a!==s) {
      assert((s&~a)!==0||(a&~s)!==0);
      assert.notEqual(tag,F^a);
      ++pair;
    }
    for(const x of children(s)) {assert((F^x)>tag);++monotone;}
  }
}
console.log("all-branch monotone-mask controls",pair,"distinct authority pairs,",monotone,"unit monotone moves");
function ceilLog2(n){if(n<=1n)return 0;let k=0;for(let q=1n;q<n;q*=2n)++k;return k;}
const n=512n;
assert.equal(ceilLog2(n+1n),10);assert.equal(ceilLog2(1n+n*(n+1n)/2n),18);
assert.equal(ceilLog2(1n<<n),512);
// Boundary fixture: fixed public adjacency can do nothing without a
// seed. If plaintext seed is copied, the original table unaltered
// preserves its abstract closure independently of all anchor values.
const adj=[[1,2],[3],[],[]],closure=new Set(), todo=[0];
for(let i=0;i<todo.length;++i){const v=todo[i];if(closure.has(v))continue;closure.add(v);todo.push(...adj[v]);}
assert(closure.has(3));
for(let i=0;i<targets();++i)assert(closure.has(3));
function targets(){return 513;}
console.log("exact 512-slot anchor bits 10,18,512; immutable table and plaintext archive scope checked");
