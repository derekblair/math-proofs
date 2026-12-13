const assert=require('node:assert/strict')
const iso=n=>Array.from({length:n},(_,i)=>i.toString(2).replace(/0/g,'').length).reduce((a,b)=>a+b,0)
const peak=(cap,L=41)=>Math.max(...Array.from({length:L+1},(_,l)=>Math.min(cap,6*l)-l))
const got=[
  40+peak(50),40+8,
  39+peak(42)+8,39+peak(12)+16,39+peak(54,8),39-9+6*9-2,
  39+peak(30)+16,39+peak(60,8),39-9+5*9,
  38+Math.max(...Array.from({length:42},(_,l)=>Math.min(54,6*l-Number(l===9))-l)),
  38+peak(42)+8,38+peak(24)+16,38+peak(30)+16,38+peak(42)+8,38+peak(24)+24,
  ...Array.from({length:5},(_,c)=>37+10*(4-c)+8*c),
  37+peak(18)+24,37+peak(12)+32,37+4+16
]
const threshold=8*41-iso(82)
assert.equal(threshold,83);assert(got.every(x=>x<threshold))
assert.deepEqual(got,[81,48,82,65,79,82,80,79,75,82,81,74,79,81,82,77,75,73,71,69,76,79,57])
console.log({threshold,got})
