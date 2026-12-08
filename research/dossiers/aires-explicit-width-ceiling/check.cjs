// Exact rational constants only; not a proof verifier.
const assert=require('node:assert/strict');
const M=10n**15n;
// e < 2719/1000: six-term factorial sum (from 0 through 6)
// plus a geometric tail beginning at 1/7! with ratio 1/8.
const eUpperN=1957n*49n+8n; // 1957/720 + 8/(7*5040)
const eUpperD=35280n;
assert(eUpperN*1000n < 2719n*eUpperD);
assert(1415n**2n>2n*1000n**2n);
assert(281n*1000n*42n>8157n*1415n);
assert(64n*4n-8n>15n**2n); // 64t²−2 ≥ (7.5t)² for t≥1
assert(M**3n>10n**44n);
assert(324n*283n<10n**8n);
assert(3600n**2n > 4n*1764n*1765n);
assert(3600n**2n*10000n < 10n**14n-1n);
assert(99n*3600n>200n*1764n);
assert(292n**2n>3n*168n**2n);
assert((75n-2n)*600n>=2n*75n*292n);
const cap=600n*3600n**2n*64n;
assert(cap===497664000000n);
assert(cap*35n**2n<M);
// exp(7/3)>10 from the first seven terms of its positive series.
let termN=1n,termD=1n,sumN=1n,sumD=1n;
for(let i=1n;i<=6n;i++){termN*=7n;termD*=3n*i;sumN=sumN*termD+termN*sumD;sumD*=termD}
assert(sumN>10n*sumD);
console.log('Exact tightened constants PASS; no source-theorem or Lean verification');
