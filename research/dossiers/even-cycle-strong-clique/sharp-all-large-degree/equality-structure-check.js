"use strict";
const assert = require("node:assert/strict");
const choose2 = n => n * (n - 1) / 2;
let p4 = 0, p5 = 0, near = 0, triangleEqual = 0, match = 0, quartet = 0, triangle = 0, tiny = 0;
const comps = adj => {
  let seen = 0, out = [];
  for (let i = 0; i < adj.length; ++i) if (!(seen >> i & 1)) {
    let c = [i]; seen |= 1 << i;
    for (const u of c) for (let v = 0; v < adj.length; ++v)
      if ((adj[u] >> v & 1) && !(seen >> v & 1)) { seen |= 1 << v; c.push(v); }
    out.push(c);
  }
  return out;
};
for (let n = 1; n <= 6; ++n) {
  const pairs = [];
  for (let i = 0; i < n; ++i) for (let j = i+1; j < n; ++j) pairs.push([i,j]);
  for (let bits = 0; bits < (1 << pairs.length); ++bits) {
    let adj = Array(n).fill(0), m = 0;
    for (let e = 0; e < pairs.length; ++e) if (bits >> e & 1) {
      const [a,b] = pairs[e]; adj[a] |= 1 << b; adj[b] |= 1 << a; ++m;
    }
    function path(x, seen, len, target) {
      if (len === target) return true;
      for (let v = 0; v < n; ++v) if ((adj[x] >> v & 1) && !(seen >> v & 1) &&
        path(v, seen | (1 << v), len + 1, target)) return true;
      return false;
    }
    if (!adj.some((_,i) => path(i, 1 << i, 1, 4))) {
      ++p4; assert(m <= n);
      if (m === n) { ++triangleEqual; assert(comps(adj).every(c => c.length === 3)); }
    }
    if (!adj.some((_,i) => path(i, 1 << i, 1, 5))) {
      ++p5; assert(2*m <= 3*n);
      if (3*n - 2*m <= 2) {
        ++near; assert(comps(adj).every(c => c.length === 4)); assert(m >= 6*n/4 - 1);
      }
    }
  }
}
function test(word, doubled, n, missing) {
  assert.equal(word.length, n);
  assert.equal(new Set(word).size, n);
  assert.equal(word.filter((a,i) => missing(a,word[(i+1)%n])).length, doubled);
}
for (let n = 4; n <= 96; ++n) for (let p = 2; p <= n/2; ++p) {
  const missing = (a,b) => a !== b && (a>>1) === (b>>1) && a < 2*p && b < 2*p;
  let word = [0,1,2,3];
  for (let v = 4; v < n; ++v) {
    const i = word.findIndex((a,j) => {
      const b = word[(j+1)%word.length];
      return !missing(a,b) && !missing(a,v) && !missing(v,b);
    });
    assert(i >= 0); word.splice(i+1,0,v);
  }
  test(word,2,n,missing); ++match;
}
const matches4 = [[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
for (let r = 2; r <= 128; ++r) for (const bad of [-1,...Array.from({length:r*6},(_,i)=>i)]) {
  const edges = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  const missing = (a,b) => {
    if (a===b || (a>>2)!==(b>>2)) return false;
    if (bad < 0 || (a>>2)!==Math.floor(bad/6)) return true;
    const [x,y] = edges[bad%6];
    return Math.min(a%4,b%4)!==x || Math.max(a%4,b%4)!==y;
  };
  const pairs = [0,1].map(p => matches4.find(m => m.every(([a,b]) => missing(4*p+a,4*p+b))));
  let word = [];
  for (let i = 0; i < 4; ++i) {
    const p = i%2, [a,b] = pairs[p][i>>1];
    word.push(4*p+a,4*p+b);
    for (let j = 2; j < r; ++j) word.push(4*j+i);
  }
  test(word,4,4*r,missing); ++quartet;
}
for (let r = 3; r <= 256; ++r) {
  const word = [];
  const initial = [[0,1],[3,4],[6,7]];
  for (let i = 0; i < 3; ++i) {
    word.push(...initial[i]);
    for (let j = 3; j < r; ++j) word.push(3*j+i);
  }
  word.push(2,5,8);
  test(word,3,3*r,(a,b)=>(a/3|0)===(b/3|0)); ++triangle;
}
for (let a=0;a<4;++a) for (let b=a+1;b<4;++b) {
  let [x,y] = [0,1,2,3].filter(v => v!==a && v!==b);
  test([a,x,b,y],4,4,(u,v)=>!(u===a&&v===b||u===b&&v===a)); ++tiny;
}
for (let k=4;k<=300;++k) {
  const n=2*k-1, D=7*(k-1)-1;
  for (let l=1;l<=n;++l) {
    const q=n-l;
    const base=l*(2*n-1+Math.max(l-2,0));
    const loss=l===1?2:l===2?2:l===3?2:2*l-3;
    const core = l===1 ? choose2(q)-1 : l===2 ? choose2(q)-q+1 :
      l===3 ? (k===4?2:choose2(q)-3*q/2+2) :
      q>k ? choose2(q)-Math.floor(l*q/2) : 0;
    assert(base-loss+choose2(n)-core < l*D);
  }
}
console.log({p4,p5,near,triangleEqual,match,quartet,triangle,tiny});
