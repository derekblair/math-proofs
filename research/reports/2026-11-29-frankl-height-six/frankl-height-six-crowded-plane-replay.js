'use strict';
const assert = require('node:assert/strict');
let seed=2329981n;
function random(m){
 seed=(seed*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);
 return seed%m;
}
let three=0,four=0,many=0;
for(let j=0;j<50000;j++){
 const n=64000000n+(j<1000?BigInt(j):random(10n**16n));
 const d0=27n*n/200n,s=j%2?d0:random(d0+1n);
 const q=j%3===0?3n:j%3===1?4n:5n+random(2397n);
 assert.ok(2352n*(q-1n)<=n);
 assert.ok(49n*q<n);
 const B=1n+s+s*(s-1n)/2n;
 assert.ok(B*100000n<913n*n*(n-98n));
 assert.ok(49n*913n*20n<9n*100000n);
 const left= n*241n*(q-2n)*100000n/100n; // (q/2−1)*4.82n, scaled.
 const right=49n*q*913n*n+(2n+3n*q)*s*50000n;
 if(q===3n){assert.ok(left>right);three++;}
 else if(q===4n){assert.ok(left>right);four++;}
 else {assert.ok(16n*n/4n>n+4n*s);many++;}
}
console.log(JSON.stringify({three,four,many}));
