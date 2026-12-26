import assert from 'node:assert/strict';
const w=(j,u)=>2*(j&7)+(u&1);
const add=(x,y)=>w((x>>1)+(y>>1),(x^y)&1);
const cut=f=>Array.from({length:16},(_,x)=>f(x>>1,x&1));
const arc=cut((j,u)=>+(((j+4*u)&7)<4));
const par=cut((j,u)=>+(u===0));
const alt=cut((j,u)=>+((u^((j>>1)&1))===0));
const put=([j,u])=>w(j,u);
const gain=(f,j,u)=>f.reduce((t,v,x)=>t+(v&&f[add(x,put([j,u]))]?1:0),0);
for(const f of [arc,par,alt])assert.equal(f.reduce((a,b)=>a+b,0),8);
assert.deepEqual([0,1,2,3,4].map(j=>[0,1].map(u=>gain(arc,j,u))),
 [[8,0],[6,2],[4,4],[2,6],[0,8]]);
for(const [j,u] of [[0,1],[4,1],[2,0],[6,0]])assert.equal(gain(alt,j,u),0);
for(const j of [1,3,5,7])for(const u of [0,1])assert.equal(gain(alt,j,u),4);
for(const [j,u] of [[0,1],[4,1],[2,1],[6,1]])assert.equal(gain(par,j,u),0);
for(const [idx,ceil,diff] of [[8,4,1],[16,7,3],[32,13,7]])
 assert.equal(idx+1-2*ceil,diff);
for(let p=6;p<=12;p++){const idx=1<<p,ceil=25*(idx>>6)+1;
 assert(32*(idx+1-2*ceil)<7*idx);}
assert(32*2193>7*10000);
assert(10000n*2n*25n+64n*2193n>64n*10000n); // e+c/2 > 1/2 after doubling.
assert(4*21930-2*39035>200); // arc improvement is much larger than .002.
assert(8*415+4*39035<256000);
console.log(JSON.stringify({cutPatterns:3}));
