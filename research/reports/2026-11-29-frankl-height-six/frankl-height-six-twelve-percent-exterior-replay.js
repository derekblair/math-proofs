'use strict';
const assert=require('node:assert/strict');
let count=0, seed=3711949n;
function random(n) {
 seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);
 return seed%n;
}
for(let j=0;j<64000;j++){
 const n=100000000n+(j<2000?BigInt(j):random(10n**17n));
 const lim=3n*n/25n,d=j%2?lim:random(lim+1n),k=n-d;
 if(!d)continue;
 const B=1n+(d-1n)+(d-1n)*(d-2n)/2n, Bplus=1n+(d+1n)+(d+1n)*d/2n;
 assert.ok(Bplus<=4n*B);
 // Avoid any rounding: k - ((91/20)(d^2/2+n+1))/k > (421/500)n.
 assert.ok(20000n*k*k-45500n*(d*d+2n*n+2n)>16840n*n*k);
 assert.ok(500n*(7n*d+16n)<421n*n);
 assert.ok(8n*405n*d<460n*n);
 assert.ok(2n*d*500n<421n*n);
 count++;
}
console.log(JSON.stringify({exactParameterChecks:count}));
