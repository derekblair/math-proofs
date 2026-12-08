// Exact rational arithmetic checkpoints, not a proof verifier.
const assert=require('node:assert/strict');
const M=10n**18n;
assert(50n*2n>99n); // (4/11-1/3)/(3/2)=2/99 > 1/50
assert(350n**2n>3n*200n**2n);
assert(10000n**2n > 4n*2500n*2501n);
assert(324n*(32n*M+3n)<M**5n);
const cap=1400n*1024n*100000000n;
assert(cap===143360000000000n);
assert(cap*42n**2n<M);
// exp(7/3)>10 from the first seven terms of its positive series.
let termN=1n,termD=1n,sumN=1n,sumD=1n;
for(let i=1n;i<=6n;i++){termN*=7n;termD*=3n*i;sumN=sumN*termD+termN*sumD;sumD*=termD}
assert(sumN>10n*sumD);
console.log('Exact constant checks PASS; no source-theorem or Lean verification');
