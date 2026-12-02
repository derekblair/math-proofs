import assert from 'node:assert/strict';
const n = 22;
const blue = [[7,10],[16,6],[0,3],[11,2],[13,17],[16,5],[21,18],[2,12],[4,6],[0,9],[19,15],[12,1],[11,20],[21,14],[5,10],[1,20],[8,3],[17,8],[7,4],[13,9],[18,15],[19,14]];
const rim = Array.from({ length: n }, (_, i) => [i, (i + 1) % n]);
const all = [...rim, ...blue];
const N = Array.from({ length: n }, () => []);
const edge = (u, v) => n * Math.min(u, v) + Math.max(u, v);
assert.equal(new Set(all.map(([u,v]) => edge(u,v))).size, 2*n);
for (const [u,v] of all) {
  assert(u !== v && Math.min(u,v) >= 0 && Math.max(u,v) < n);
  N[u].push(v); N[v].push(u);
}
assert(N.every(ns => ns.length === 4));
const R = p => rim.filter((_,i) => i%2 === p);
function countMatchings(p) {
  const fixed = new Set(R(p).map(([u,v]) => edge(u,v)));
  const mate = Array(n);
  for (const [u,v] of R(p)) { mate[u] = v; mate[v] = u; }
  const other = Array(n);
  let matchings = 0, hamilton = 0;
  function visit(S) {
    if (!S.length) {
      matchings++;
      let u = 0;
      for (let h=1; h<=n/2; h++) {
        u = other[mate[u]];
        if (u === 0) { if (h === n/2) hamilton++; return; }
      }
      throw Error('no return from a permutation');
    }
    const [u,...us] = S;
    for(const v of N[u]) if(us.includes(v) && !fixed.has(edge(u,v))) {
      other[u] = v; other[v] = u;
      visit(us.filter(x => x !== v));
    }
  }
  visit(rim.map(([u]) => u));
  return [matchings,hamilton];
}
assert.deepEqual([countMatchings(0), countMatchings(1)], [[22,1],[22,1]]);

// Independent direct path enumeration, without perfect matchings.
const path = [0], full = (1 << n)-1;
let total = 0, properSimpleBlue = 0, phases=[0,0];
function paths(u, mask) {
  if (mask === full) {
    if (path[1] >= u || !N[u].includes(0)) return;
    total++;
    const present = new Set(path.map((v,i) => edge(v, path[(i+1)%n])));
    for (let p=0;p<2;p++) if(R(p).every(([x,y]) => present.has(edge(x,y)))) phases[p]++;
    const missing = rim.map(([x,y]) => !present.has(edge(x,y)));
    if (missing.some(Boolean) && missing.every((b,i) => !b || !missing[(i+1)%n])) properSimpleBlue++;
    return;
  }
  for (const v of N[u]) if (!(mask & (1<<v))) {
    path.push(v); paths(v, mask | (1<<v)); path.pop();
  }
}
paths(0,1);
assert.deepEqual([total,properSimpleBlue,phases], [5051,461,[1,1]]);
const witness = [0,1,2,3,4,5,6,7,8,17,16,15,18,19,20,21,14,13,12,11,10,9];
assert.equal(new Set(witness).size,n);
assert(witness.every((u,i)=>N[u].includes(witness[(i+1)%n])));
const present = new Set(witness.map((u,i)=>edge(u,witness[(i+1)%n])));
assert.deepEqual(rim.filter(([u,v])=>!present.has(edge(u,v))).map(([u])=>u), [8,14,17,21]);

let vertexTriples=0;
for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) for (let k=j+1;k<n;k++) {
  const removed = (1<<i)|(1<<j)|(1<<k), root = rim.find(([u])=>!(removed & (1<<u)))[0];
  let added = removed | (1<<root);
  const stack=[root];
  while(stack.length) for(const v of N[stack.pop()]) if(!(added & (1<<v))) {
    added |= 1<<v; stack.push(v);
  }
  assert.equal(added,full); vertexTriples++;
}
let shoreTests=0, cuts=0;
function shore(redBreaks) {
  let mask=0,on=false;
  for(let u=0;u<n;u++){if(on)mask|=1<<u;if(redBreaks.includes(u))on=!on;}
  const crossing = all.filter(([u,v]) => ((mask>>u)^(mask>>v))&1).length;
  if(crossing<=4) {
    const side = rim.filter(([u])=>mask & (1<<u)).length;
    assert(crossing===4 && Math.min(side,n-side)===1); cuts++;
  }
  shoreTests++;
}
for(let i=0;i<n;i++) for(let j=i+1;j<n;j++){
  shore([i,j]);
  for(let k=j+1;k<n;k++) for(let l=k+1;l<n;l++) shore([i,j,k,l]);
}
assert.deepEqual([vertexTriples,shoreTests,cuts],[1540,7546,22]);
console.log({total,properSimpleBlue,phases,vertexTriples,shoreTests,cuts});
