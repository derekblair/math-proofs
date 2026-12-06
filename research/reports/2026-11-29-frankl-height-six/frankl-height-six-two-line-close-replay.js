'use strict';
const assert=require('node:assert/strict');
let pairs=0, coverPairs=0;
for (let s=1;s<=7;s++){
 const U=(1<<s)-1;
 for(let a=0;a<=U;a++)for(let b=0;b<=U;b++)if((a|b)===U){
  const seen=new Set();
  for(let X=0;X<=U;X++)if((X&a)===a)
   for(let Y=0;Y<=U;Y++)if((Y&b)===b){
    const Z=X&Y;
    assert.equal(a|(Z&b),X);
    assert.equal(b|(Z&a),Y);
    assert.ok(!seen.has(Z));seen.add(Z);pairs++;
   }
  coverPairs++;
 }
}
let numeric=0, p=317731n;
function random(m){p=(p*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);return p%m;}
for(let i=0;i<50000;i++){
 const n=64000000n+(i<1000?BigInt(i):random(10n**16n));
 const maxd=27n*n/200n,d=i%2?maxd:random(maxd+1n);
 assert.ok(100n*(5n*d+6n)<72n*n);
 assert.ok(72n*n<73n*n-5069000n);
 const B=1n+d+(d*(d-1n))/2n;
 assert.ok(100000n*B < 913n*n*(n-98n));
 assert.ok(49n*913n*20n < 9n*100000n);
 assert.ok(2n*d*25n < 7n*n);
 numeric++;
}
console.log(JSON.stringify({coverPairs,pairs,numeric}));
