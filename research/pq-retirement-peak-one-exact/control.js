"use strict";
const assert = require("node:assert/strict");
const pc = x => { let c=0; for(;x;x&=x-1) ++c; return c; };
const children = x => {
  const out=[];
  for(let z=x;z;z&=z-1) if(x^(z&-z)) out.push(x^(z&-z));
  return out;
};
const cost = g => {
  const incoming = new Map();
  for(const [a,b] of g) {
    if(!incoming.has(b)) incoming.set(b,new Set());
    incoming.get(b).add(a);
  }
  return [...incoming.values()].reduce((x,s)=>x+s.size-1,0);
};
const formula=n => n<2?0:(n-2)*(2**(n-1)-1);
function checkGraph(F,adj) {
  let visits=0;
  function walk(s) {
    ++visits;
    let ret=0;
    if(pc(s)===1) { assert.equal(adj.get(s).length,0); return s; }
    for(const t of adj.get(s)) {
      assert.equal(pc(s^t),1);
      assert.equal(s&t,t);
      ret |= walk(t);
    }
    assert.equal(ret,s);
    return ret;
  }
  assert.equal(walk(F),F);
  const edges = [...adj].flatMap(([s,t])=>t.map(a=>[s,a]));
  assert.equal(cost(edges),edges.length-adj.size+1);
  return [cost(edges),visits];
}
let totalPrefixes=0;
for(let n=1;n<=7;++n) {
  const F=(1<<n)-1;
  const adj=new Map(Array.from({length:F},(_,i)=>[i+1,children(i+1)]));
  const [v,visits]=checkGraph(F,adj);
  assert.equal(v,formula(n));
  totalPrefixes+=visits;
}
console.log("canonical independent policies n=1..7;",totalPrefixes,"prefixes; wraps",Array.from({length:8},(_,n)=>formula(n)).join(","));

function parts(n) {
  const out=[];
  function go(a,m) {
    if(a.length===n) {out.push(a);return;}
    for(let i=0;i<=m+1;++i) go([...a,i],Math.max(m,i));
  }
  go([],-1);
  return out;
}
// Independent quotient of the literal retirement history tree by arbitrary
// partitions at equal-capacity labels. No depth assumed by the theorem;
// this finite test models direct crossings plus a terminal consolidation.
let nsChoices=0, sinkChoices=0, extraMin=[];
for(let n=2;n<=4;++n) {
  const F=(1<<n)-1, byMask=new Map(), hist=[];
  function visit(s,p) {
    const v=hist.length;
    hist.push([s,p]);
    if(!byMask.has(s)) byMask.set(s,[]);
    byMask.get(s).push(v);
    for(const t of children(s)) visit(t,v);
  }
  visit(F,-1);
  const mid=[...byMask].filter(([s])=>pc(s)>1);
  const leaf=[...byMask].filter(([s])=>pc(s)===1);
  let least=Infinity, leastNoncanonical=Infinity;
  const id=[];
  function assign(s,vs,a) {
    for(let i=0;i<vs.length;++i) id[vs[i]]=s+":"+a[i];
  }
  function go(i,cloned){
    if(i<mid.length) {
      const [s,vs]=mid[i];
      for(const a of parts(vs.length)){
        assign(s,vs,a); go(i+1,cloned || a.some(x=>x!==0));
      }
      return;
    }
    ++nsChoices;
    const edge=[];
    for(const [s,ls] of mid) for(const v of ls) {
      const p=hist[v][1];
      if(p>=0) edge.push([id[p],id[v]]);
    }
    let k=cost(edge);
    for(const [s,vs] of leaf) {
      let loc=Infinity;
      for(const a of parts(vs.length)) {
        ++sinkChoices;
        assign(s,vs,a);
        const graph=vs.map(v=>[id[hist[v][1]],id[v]]);
        for(const w of new Set(vs.map(v=>id[v]))) graph.push([w,"sink:"+s]);
        const v=cost(graph);
        assert(v>=0);
        loc=Math.min(loc,v);
      }
      k+=loc;
    }
    least=Math.min(least,k);
    if(cloned) leastNoncanonical=Math.min(leastNoncanonical,k);
  }
  go(0,false);
  assert.equal(least,formula(n));
  if(n===4) assert.equal(leastNoncanonical,formula(n)+1);
  extraMin.push(leastNoncanonical);
}
console.log("history quotients n=2..4;",nsChoices,"nonterminal partitions;",sinkChoices,"conditional singleton partitions; cheapest nontrivial n4 alias =",extraMin[2]);
// Independently materialize every reachable restricted unit-deletion policy
// on three slots, by starting from every edge subset. Ignore unreachable
// labels. For an eligible policy build the canonical DAG and audit its real
// reachable terminal sets for all prefixes (not merely declared labels).
const R=7, all=Array.from({length:R},(_,i)=>i+1).flatMap(s=>children(s).map(t=>[s,t]));
let valid=0, restricted=0, last=-1, first=Infinity;
const seen=new Set();
for(let bits=0;bits<2**all.length;++bits) {
  const adj=new Map();
  function rec(s) {
    if(adj.has(s)) return;
    const next=[];
    for(let i=0;i<all.length;++i) if((bits>>i&1)&&all[i][0]===s) next.push(all[i][1]);
    adj.set(s,next);
    for(const t of next) rec(t);
  }
  rec(R);
  const sig=[...adj].map(([s,t])=>s+":"+t.join(",")).join(";");
  if(seen.has(sig)) continue;
  seen.add(sig);
  const reaches=new Map();
  function span(s) {
    if(reaches.has(s)) return reaches.get(s);
    let r=pc(s)===1?s:0;
    for(const t of adj.get(s)) r|=span(t);
    reaches.set(s,r);
    return r;
  }
  if([...adj.keys()].some(s=>span(s)!==s)) continue;
  ++valid;
  const [c,visits]=checkGraph(R,adj);
  if(adj.size<R||c<formula(3)) ++restricted;
  first=Math.min(first,c); last=Math.max(last,c);
  assert(visits>=adj.size);
}
assert.equal(last,3);
assert(first<last && restricted>0);
console.log("restricted exhaustive n=3;",all.length,"available edges;",seen.size,"reachable edge patterns;",valid,"eligible;",restricted,"genuinely restricted; wrap range",first,last);
