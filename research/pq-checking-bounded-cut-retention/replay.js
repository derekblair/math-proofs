"use strict";
const assert=require("node:assert/strict");
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
let cases=0,positive=0,negative=0;
for(let code=0;code<512;code++){
 const sets=Array.from({length:3},(_,i)=>code>>(i*3)&7);
 // Three desired retained banks, one omitted last bank, fourth mode sees all.
 const direct=new Int8Array(16).fill(100); direct[0]=0;
 for(let t=0;t<=4;t++)for(const m of [...sets,15]){
  const live=m & (15 ^ ((1<<t)-1)), old=direct.slice();
  for(let a=0;a<16;a++)if(old[a]+1<direct[a|live])direct[a|live]=old[a]+1;
 }
 assert.equal(direct[15],1);
 for(let b=0;b<=3;b++){
  const cover=Array.from({length:8},(_,i)=>i).some(S=>pop(S)<=b&&sets.reduce((x,y,i)=>(S>>i&1)?(x|y):x,0)===7);
  assert.equal(cover,direct[7]<=b);
  positive+=cover;negative+=!cover;cases++;
 }
}
assert.equal(cases,2048);
console.log(JSON.stringify({cases,counterexample:positive,preserving:negative}));
