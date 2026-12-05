'use strict';
const assert=require('node:assert/strict');
let covers=0, tested=0;
for(let m=1;m<=6;m++){
 const U=(1<<m)-1;
 for(let a=0;a<=U;a++)for(let b=0;b<=U;b++)for(let c=0;c<=U;c++)
  if(((a&b)|(a&c)|(b&c))===U){
   const seen=new Set();covers++;
   for(let x=a;;x=(x+1)|a){
    for(let y=b;;y=(y+1)|b){
     for(let z=c;;z=(z+1)|c){
      const w=x&y&z;
      assert.equal(x,a|w);assert.equal(y,b|w);assert.equal(z,c|w);
      assert.ok(!seen.has(w));seen.add(w);tested++;
      if(z===U)break;
     }
     if(y===U)break;
    }
    if(x===U)break;
   }
  }
}
let seed=81831n;
function random(k){seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);return seed%k;}
for(let j=0;j<50000;j++){
 const n=64000000n+(j<1000?BigInt(j):random(10n**17n));
 assert.ok(20n*n-300n>=19n*n);
 assert.ok(19n*n-862900n>18n*n);
 assert.ok(80n*(n+40n)*(n+40n)<=100n*n*n);
 assert.ok(n>918n*50000n);
 assert.ok(n>450100n);
 assert.ok(8n*89n**3n>5n*100n**3n);
}
console.log(JSON.stringify({covers,tested,numeric:50000}));
