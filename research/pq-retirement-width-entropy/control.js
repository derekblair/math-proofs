"use strict";
const assert=require("node:assert/strict");
let rng=2773;
const next=()=>(rng=(Math.imul(1664525,rng)+1013904223)>>>0);
const pc=x=>{let a=0; for(;x;x&=x-1) ++a; return a};
function allReach(adj,start) {
  const seen=new Set([start]), q=[start];
  for(let i=0;i<q.length;++i) for(const v of adj[q[i]]) if(!seen.has(v)) {seen.add(v);q.push(v)}
  return seen;
}
let cases=0, caps=0, pair=0, twins=0, nontrivial=0, cuts=0, antichains=0, layered=0;
for(let trial=0;trial<3600;++trial) {
  const n=1+(next()%8), aux=1+((next()>>>12)%16), m=n+aux;
  const all=Array.from({length:m},()=>[]), free=all.map(()=>[]);
  // All original terminals are sinks. Deliberately allow zero paid
  // arcs, repeated paid sources, and paid arcs out of deep free paths.
  const marks=all.map(()=>[]), paid=[];
  for(let j=1;j<m;++j) {
    let F=j-1;
    F=Math.min(F,aux-1);
    const q=next()>>>10;
    const freeP=q%4!==0?q%(F+1):-1;
    if(freeP>=0) {free[freeP].push(j); all[freeP].push(j)}
    if(trial%5!==0) for(let i=0;i<=F;++i) if(i!==freeP&&(next()>>>20)%21<2) {
      paid.push([i,j]); all[i].push(j);
    }
  }
  function terminalBit(v) {return v<aux?0:1<<(v-aux)}
  const C=all.map((_,i)=>[...allReach(all,i)].reduce((a,v)=>a|terminalBit(v),0));
  for(let j=aux;j<m;++j) marks[j].push([j-aux, terminalBit(j)]);
  paid.forEach(([a,b],i)=>marks[a].push([i+n,C[b]]));
  const markerSets=[];
  for(let j=0;j<m;++j) {
    const seen=allReach(free,j);
    const fTokens=[...seen].flatMap(x=>marks[x]);
    const L=fTokens.reduce((v,x)=>v|x[1],0);
    const marker=fTokens.reduce((v,x)=>v|(1n<<BigInt(x[0])),0n);
    assert.equal(L,C[j]);
    markerSets.push(marker);
    if(L!==[...seen].reduce((a,v)=>a|terminalBit(v),0)) ++nontrivial;
  }
  ++cases;
  twins+=marks.filter(xs=>xs.length>=2).length;
  caps+=C.length;
  const masks=[...new Set(markerSets.filter(x=>x!==0n))];
  let leaves=0;
  for(let i=0;i<masks.length;++i) {
    let smaller=false;
    for(let j=0;j<masks.length;++j) if(j!==i) {
      ++pair;
      const g=masks[i]&masks[j];
      assert(g===masks[i]||g===masks[j]||g===0n);
      if(g===masks[j]) smaller=true;
    }
    if(!smaller) ++leaves;
  }
  assert(leaves<=n+paid.length);
  ++antichains;
  const live=[...new Set(C.filter(x=>x!==0))];
  assert(live.length<=masks.length);
  assert(masks.length<=2*(n+paid.length)-1);
  if(n<=7) {
    // Solve the live-state static dictionary exactly by repeated unions.
    let a=new Set([0]);
    for(let s=1;s<=Math.min(3,n);++s) {
      const z=new Set(a);
      for(const c of live) for(const x of a) z.add(c|x);
      a=z;
      assert(BigInt(a.size)<=binSum(BigInt(live.length),s));
      ++layered;
      cuts+=a.size;
    }
  }
}
console.log("independent graph reachability",cases,"DAGs",caps,"seed capabilities",twins,"collocated marker vertices",nontrivial,"genuinely paid changes");
console.log("laminar audit",pair,"ordered token-set comparisons",antichains,"minimal marker antichains",layered,"dictionary-width cases",cuts,"distinct live-set occurrences");
function binSum(D,s) {
  let c=1n,r=1n;
  for(let i=1;i<=s&&BigInt(i)<=D;++i) {
    c=c*(D+1n-BigInt(i))/BigInt(i);r+=c;
  }
  return r;
}
function f(b) {return b<2?0n:BigInt(b-2)*(2n**BigInt(b-1)-1n);}
function upper(n,s) {
  const b=Math.floor(n/s),r=n%s;
  return BigInt(s-r)*f(b)+BigInt(r)*f(b+1);
}
function lower(n,s) {
  const target=2n**BigInt(n), N=BigInt(n);
  const enough=w=>binSum(2n*(N+w)-1n,s)>=target;
  let a=0n,b=upper(n,s);
  assert(enough(b));
  while(a<b){
    const t=(a+b)>>1n;
    if(enough(t)) b=t; else a=t+1n;
  }
  assert(enough(a)&& (a===0n||!enough(a-1n)));
  return a;
}
let trans=0,states=0,partitions=0;
for(let n=1;n<=13;++n) for(let s=1;s<=n;++s) {
  let lo=0, arcCost=0;
  const blocks=[];
  for(let i=0;i<s;++i) {
    const b=Math.floor(n/s)+ +(i<n%s), top=(1<<b)-1;
    const graph=Array.from({length:top+1},()=>[]);
    const indeg=Array(top+1).fill(0);
    for(let x=1;x<=top;++x) for(let j=0;j<b;++j) if((x>>j&1)&&pc(x)>1) {
      const child=x^(1<<j);
      graph[x].push(child);
      ++indeg[child];
    }
    for(let x=1;x<=top;++x) {
      const caps=[...allReach(graph,x)].filter(y=>pc(y)===1).reduce((a,y)=>a|y,0);
      assert.equal(caps,x);
    }
    arcCost+=indeg.reduce((z,a)=>z+Math.max(a-1,0),0);
    blocks.push([lo,b,top,graph]); lo+=b;
  }
  assert.equal(BigInt(arcCost),upper(n,s));
  ++partitions;
  // All quiescent states and every legal retirement, using the actual
  // block transitions. No representation is rebuilt from setup.
  for(let M=0;M<1<<n;++M) {
    ++states;
    let used=0, R=0;
    for(const [lo,b,top,graph] of blocks) {
      const x=(M>>lo)&top;
      if(x) {++used; R|=x<<lo}
      for(let j=0;j<b;++j) if(x>>j&1) {
        const child=x^(1<<j);
        if(child) assert(graph[x].includes(child));
        assert.equal((R & ~(top<<lo)) | child<<lo, R^(1<<(lo+j)));
        ++trans;
      }
    }
    assert.equal(R,M); assert(used<=s);
  }
}
console.log("balanced online audit",partitions,"parameter pairs",states,"full live sets",trans,"one-element retirements");
let rows=0;
for(let n=1;n<=128;++n) for(let s=1;s<=n;++s){
  assert(lower(n,s)<=upper(n,s)); ++rows;
}
console.log("exact integer bound cross-check",rows,"rows");
for(const s of [2,3,8,16]) {
  console.log("n=512 s="+s+" exact dictionary lower="+lower(512,s)+" balanced upper="+upper(512,s));
}
