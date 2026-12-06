'use strict';
const assert = require('node:assert/strict');
let seed = 41790320n;
function random(k) {
  seed = (2862933555777941757n * seed + 3037000493n) & ((1n<<64n)-1n);
  return Number(seed % BigInt(k));
}
let supports = 0, families = 0, pairs = 0;
for (let it=0; it<3200; it++) {
  const n=6+random(6), k=Math.floor(n/2);
  const H=[(1<<k)-1, ((1<<n)-1)^((1<<k)-1)];
  if (it%2) H[1] &= ~(1<<(n-1)); // Optionally leave exterior points.
  const G = new Set([0, ...H]);
  for (const h of H)
    for (let j=0;j<n;j++) if ((1<<j)&h) G.add(1<<j);
  // Add partial witnesses with free exterior bits, then close under intersections.
  for (let j=0;j<n;j++) for (let i=0;i<2;i++) {
    if (!((1<<j)&H[1-i]) || !random(3)) continue;
    G.add(H[i] | (1<<j) | (random(1<<n)&~(H[0]|H[1])));
  }
  for (const X of G) for (const Y of G) G.add(X&Y);
  const A=[new Map(),new Map()];
  const R=new Set();
  for (const X of G) {
    const [p,q]=H.map(h=>X&h);
    assert.ok(!p || p===H[0] || !(p&(p-1)));
    assert.ok(!q || q===H[1] || !(q&(q-1)));
    if (p===H[0] && q && q!==H[1]) A[1].set(q,X);
    if (q===H[1] && p && p!==H[0]) A[0].set(p,X);
    if (p!==H[0] && q!==H[1]) R.add(X);
  }
  const seen=new Set();
  for (const [x,X] of A[0]) for (const [y,Y] of A[1]) {
    const Z=X&Y;
    assert.ok(R.has(Z) && !seen.has(Z));
    assert.equal(Z&H[0],x);
    assert.equal(Z&H[1],y);
    seen.add(Z);
    pairs++;
  }
  supports+=seen.size;
  families++;
}
let margins=0;
for (let denom=8n; denom<=320n; denom++)
  for (let num=0n; num*8n<denom; num++) {
    const gap=denom-8n*num;
    const L2=(88n*denom+gap-1n)/gap;
    const usedL2=L2>=400n?L2:400n;
    assert.ok(22n*4n*denom<=gap*usedL2);
    assert.ok(44n*denom*4n<(denom-num)*usedL2);
    // 1 - 8δ - 2η - 22/L² ≥ (1 - 8δ)/2.
    assert.ok(gap*usedL2>=88n*denom);
    margins++;
  }
console.log({families,pairs,supports,margins});
