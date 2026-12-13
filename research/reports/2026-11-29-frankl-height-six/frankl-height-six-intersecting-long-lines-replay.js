'use strict';
const assert = require('node:assert/strict');
const B = x => 1n + x + x*(x-1n)/2n;
let certified = 0;
let seed = 427223n;
const random = k => {
  seed = (6364136223846793005n*seed + 1442695040888963407n) & ((1n << 64n)-1n);
  return seed % k;
};
function check(n, a, b) {
  if (!(n >= 200n && b >= 2n && a >= b && a+b+1n <= n && a*b >= 2n*n)) return;
  const d = n-a-1n;
  const cap = 3n*a >= 2n*n ? n*n : 2n*n*n;
  assert.ok((4n*B(d-1n)+n)*a <= cap*(a-3n));
  assert.ok(B(d+1n)*a <= cap*(a-1n));
  const residualLow = a*b*(a+b-1n)-a*n;
  // Compare the exact rational cap (without rounding) to a lower bound.
  assert.ok(cap*(a+b) + n*a*b < residualLow*a*b);
  certified++;
}
for (let n=200n; n<=325n; n++)
  for (let a=20n; a<=n-3n; a++)
    for (let b=2n; b<=a && a+b+1n<=n; b++) check(n,a,b);
const exhaustive = certified;
for (let i=0; i<50000; i++) {
  const n = 200n + random(10n**9n);
  const a = 20n + random(n-22n);
  const b = 2n + random(a-1n);
  check(n,a,b);
  check(n,a,(2n*n+a-1n)/a);  // Exact threshold, rounded up.
}
console.log({ exhaustive, sampled: certified-exhaustive, certified });
