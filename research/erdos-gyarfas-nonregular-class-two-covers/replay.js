'use strict';
const assert = require('node:assert/strict');
let checks = 0;
for (const p of [3,5,7,11,13]) {
  const mod = x => ((x % p) + p) % p;
  const mul = ([a,b,c],[d,e,f]) => [mod(a+d),mod(b+e),mod(c+f+a*e)];
  const inv = ([a,b,c]) => [mod(-a),mod(-b),mod(-c+a*b)];
  const all = Array.from({length:p**3}, (_,i) => [i%p,Math.floor(i/p)%p,Math.floor(i/(p*p))]);
  const reps = all.filter(([a])=>a===0);
  const key = ([a,b,c]) => mod(b)*p+mod(c-a*b);
  const id = [0,0,0];
  for (const g of all) {
    assert.deepEqual(mul(g,inv(g)),id);
    const moved = reps.filter(t=>key(mul(t,g))!==key(t)).length;
    if (g.some(Boolean)) assert(moved>0);
    const exact = reps.length - moved;
    if (g[1]!==0 || g[0]===0) assert.equal(exact,g.some(Boolean)?0:p*p);
    else assert.equal(exact,p);
    checks++;
  }
  for (let omit=0;omit<p;omit++) {
    const targets = Array.from({length:p},(_,z)=>[1,0,z]).filter(g=>g[2]!==omit);
    const survivors = reps.filter(t=>targets.every(g=>key(mul(t,g))!==key(t)));
    assert.equal(survivors.length,p);
    assert.equal(survivors.filter(t=>key(mul(t,[1,0,omit]))!==key(t)).length,0);
    checks+=2;
  }
  for (const g of all.filter(([a,b]) => a!==0 || b!==0)) {
    const conj = new Set(all.map(t=>mul(mul(t,g),inv(t)).join(',')));
    assert.equal(conj.size,p);
    checks++;
  }
}
for (let n=1;n<=400;n++) {
  const forbidden=new Set(Array.from({length:n},(_,i)=>i-n));
  const sheet = 1;
  const cosetKey=([a,b,c])=>[b,c-a*b].join(',');
  for (const z of forbidden) assert.notEqual(cosetKey([1,sheet,z]),cosetKey([0,sheet,0]));
  checks+=n;
}
console.log('PASS '+checks+' exact coset and conjugacy controls');
