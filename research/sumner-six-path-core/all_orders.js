'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');
const {width7} = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const sizes = new Map([['1/2/33', 4], ['1/2/49', 18], ['1/3/32', 4], ['3/4/33', 18], ['3/4/49', 54]]);
let signatures = 0;
for (const [word, groups] of Object.entries(width7)) {
  for (const {im, om, remain} of groups) {
    const group = `${word}/${im}/${om}`;
    assert.equal(remain.length, sizes.get(group));
    sizes.delete(group);
    for (const q of remain) {
      assert.equal(q.length, 12);
      for (let v = 0; v < 12; ++v) {
        const mask = v < 6 ? im : om;
        assert(Number.isInteger(q[v]) && q[v] >= 0 && q[v] <= 3);
        assert.equal(q[v] > 0, Boolean(mask & (1 << (v % 6))));
      }
      assert(q[word === '1' ? 1 : 2] >= 2);
      if (group === '1/2/33' || group === '1/2/49') assert.equal(q[6], 1);
      if (group === '1/2/33' || group === '1/3/32') assert(q[11] >= 2);
      if (group === '1/3/32') assert.equal(q[0], 1);
      ++signatures;
    }
  }
}
assert.equal(sizes.size, 0);
assert.equal(signatures, 98);
let checks = 0;
for (let x=2; x<=40; ++x)
  for (let z=1; z<=40; ++z)
    for (let w=1; w<=40; ++w)
      for (let y=1; y<=40; ++y) {
        const t=y+w+z, n=x+t+6, Y=Math.max(y,z), delta=y+w-z;
        const split=2*(x+z)+6, Q=Math.ceil(t/2)+7-x;
        if (y+w>=x+z+1) {
          assert(n-1>=split);
        } else {
          const upper=Math.min(2*(x+t-Y)+7,split-1);
          const denom=upper-(t+4);
          if (denom>0) assert((x+t+5)*(2*x+1)>Q*denom);
          if (x>=3) assert(12*((t+19*x-55)/12)>0);
          else if (delta<=0) assert(10*(t+7)>7*(t+11));
          else assert(delta<=2 && 10*(t+7)>4*(t+11));
        }
        if (z===1) assert(2*x+t-2*z>=5);
        ++checks;
      }
console.log(`all-orders terminal hypotheses: ${signatures} capped types; arithmetic smoke grid ${checks} positive tuples`);
