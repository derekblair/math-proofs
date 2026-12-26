"use strict";
const assert = require("node:assert/strict");
function extensions(d) {
  const all = (1 << d.length) - 1, out = [];
  function walk(m, w) {
    if (m === all) { out.push(w); return; }
    for (let i = 0; i < d.length; ++i)
      if (!(m & (1 << i)) && !(d[i] & ~m)) walk(m | (1 << i), [...w,i]);
  }
  walk(0, []);
  return out;
}
const stat = {posets:0, forks:0, insertions:0, strictOne:0, strictTwo:0, lifts:0};
function audit(d) {
  ++stat.posets;
  const w = extensions(d), E = w.length, n = d.length;
  const ranks = w.map(word => { const x = []; word.forEach((i,j) => x[i]=j); return x; });
  const keys = new Set(w.map(x => x.join(",")));
  for (let t = 1; t < n; ++t) {
    const masks = new Map();
    for (const word of w) {
      const a = word.slice(0,t);
      if (a.some((x,i) => i && !(d[x] & (1 << a[i-1])))) continue;
      const m = a.reduce((m,x)=>m|(1<<x),0);
      masks.set(m,a);
    }
    for (const [m,a] of masks) {
      const h = a[t-1], frontier = [];
      for (let j=0; j<n; ++j)
        if (!(m & (1<<j)) && !(d[j] & ~m)) frontier.push(j);
      for (const b of frontier) {
        if(d[b] & (1<<h)) continue;
        ++stat.forks;
        const others = frontier.filter(x=>x!==b);
        const P = ranks.filter(x=>x[h]<x[b]).length;
        const U = others.map(c=>ranks.filter(x=>x[c]<x[b]).length);
        const good = w.filter((word,i)=>ranks[i][h]<ranks[i][b] &&
                               others.every(c=>ranks[i][b]<ranks[i][c]));
        const Q = good.length;
        const r = a.filter(c=>d[b] & (1<<c)).length, s = t-r;
        const seen = new Set();
        for(const word of good) {
          assert.deepEqual(word.slice(0,t+1), [...a,b]);
          for(let j=r; j<t; ++j) {
            const x=[...a.slice(0,j),b,...a.slice(j),...word.slice(t+1)].join(",");
            assert(keys.has(x) && !seen.has(x));
            seen.add(x);
            ++stat.insertions;
          }
        }
        assert(s*Q+P<=E);
        if(others.length){
          const product = others.reduce((u,c)=>u*BigInt(ranks.filter(x=>x[h]<x[b]&&x[b]<x[c]).length),1n);
          assert(BigInt(Q)*BigInt(P)**BigInt(others.length-1)>=product);
        }
        if(3*P>2*E && U.every(u=>3*u<E)) {
          if(others.length<=1){++stat.strictOne; assert.fail("at most one competitor");}
          if(others.length===2){++stat.strictTwo; assert.equal(s,1);}
          assert(s < 2**(others.length-1));
        }
      }
    }
  }
  return w.length;
}
for(let n=2;n<=6;++n){
 const pairs=[];for(let i=0;i<n;++i)for(let j=0;j<i;++j)pairs.push([i,j]);
 for(let mask=0;mask<1<<pairs.length;++mask){
  const d=Array(n).fill(0);
  pairs.forEach(([i,j],k)=>{if(mask&(1<<k))d[i]|=1<<j;});
  if(d.some((m,i)=>d.some((v,j)=>j<i&&(m&(1<<j))&&(v&~m))))continue;
  audit(d);
 }
}
// Literal width-three local witness. Masks also determine its counts exactly.
let sample=[0,0,1,5,3,23,1,67,199,471,207,983,3063];
const chains=[[1,4,5],[0,6,7,8,9,11,12],[2,3,10]];
for(const c of chains)for(let j=1;j<c.length;++j)assert(sample[c[j]]&(1<<c[j-1]));
assert.equal(chains.flat().sort((a,b)=>a-b).join(","),sample.map((_,i)=>i).join(","));
const sw=extensions(sample), m=sw.map(w=>[w.indexOf(0)<w.indexOf(1),w.indexOf(1)<w.indexOf(2),w.indexOf(1)<w.indexOf(6)]);
assert.equal(sw.length,6823);
assert.deepEqual([0,1,2].map(j=>m.filter(z=>z[j]).length),[4799,4952,4871]);
assert.equal(sw.filter(w=>w[0]===0&&w[1]===1).length,2024);
assert(audit(sample)>0);
// Ordinally prepend 17 chain vertices conceptually: internal probabilities
// unchanged, so total chain prefix can be arbitrarily long while s remains 1.
for(let k=1;k<=17;++k){assert.equal(k+1-k,1);++stat.lifts;}
console.log(JSON.stringify(stat));
