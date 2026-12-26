"use strict";
const assert=require("node:assert/strict");
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
let instances=0, comparisons=0, endpoints=0;
for(let code=0;code<4096;code++){
 const sets=Array.from({length:4},(_,i)=>code>>(3*i)&7);
 if(sets.reduce((a,b)=>a|b,0)!==7)continue;
 instances++;
 // Modes 0..2 correspond to universe elements; mode 3 sees everything.
 const visible=[15,...sets.map(x=>15^x)];
 const events=[];
 for(let t=0;t<=5;t++)for(let z=0;z<4;z++){
  let B=0;for(let j=t;j<5;j++)if(visible[j]>>z&1)B|=1<<j;
  events.push(B);
 }
 assert(events.includes(31));endpoints+=events.length;
 let best=5,cover=4;
 for(let J=1;J<32;J+=2){
  let covered=0;
  for(let i=0;i<4;i++)if(J>>(i+1)&1)covered|=sets[i];
  const good=events.every(B=>(B&J)!==J||B===31);
  assert.equal(good,covered===7);
  comparisons++;
  if(good)best=Math.min(best,pop(J));if(covered===7)cover=Math.min(cover,pop(J)-1);
 }
 assert.equal(best,1+cover);
}
assert.equal(comparisons,16*instances);
console.log(JSON.stringify({instances,comparisons,endpoints}));
