"use strict";
const assert=require("node:assert/strict");
const base=[0,1,3,7,15,31,191,1,143,255,255];
const tail=[0,0,0,4,3,12,46,19,19,275,895,147];
function enumerate(d, vertices){
 const M=vertices.reduce((m,i)=>m|1<<i,0), words=[];
 function walk(used,w) {
   if(used===M){words.push(w);return;}
   for(const i of vertices)
     if(!(used&(1<<i))&&!(d[i]&M&~used))walk(used|1<<i,[...w,i]);
 }
 walk(0,[]);return words;
}
const range=n=>Array.from({length:n},(_,i)=>i);
function exact(d,prev,lo,b,hi,a,flag){
 const w=enumerate(d,range(d.length)), L=enumerate(d,lo), V=enumerate(d,hi), U=enumerate(d,[b,...hi]);
 const fully=w.filter(z=>z.indexOf(a)<z.indexOf(b));
 const early=w.filter(z=>z.indexOf(b)<z.indexOf(a)); let slots=0,lg=0;
 for(const v of L){
   const avail=v.findLastIndex(i=>d[b]&(1<<i));
   assert.equal(v.at(-1),a);
   assert(avail<v.length-1);
   const k=v.length-1-avail;
   assert(k>=1);
   if(flag(v)){++lg;assert(k>=prev.length);}
   slots+=k;
 }
 assert.equal(fully.length,L.length*U.length);
 assert.equal(early.length,V.length*slots);
 assert.equal(w.length,early.length+fully.length);
 assert.equal(fully.filter(flag).length,lg*U.length);
 assert.equal(U.filter(z=>z[0]===b).length,V.length);
 return w.length;
}
const w=enumerate(base,range(base.length)), F=z=>z.indexOf(6)<z.indexOf(8), lower=z=>z.indexOf(7)<z.indexOf(4), before=(i,j)=>w.filter(z=>z.indexOf(i)<z.indexOf(j)).length;
assert.equal(w.length,66);
assert.deepEqual([[6,8],[8,9],[8,10],[7,4],[0,4]].map(([i,j])=>before(i,j)),[36,48,48,48,66]);
assert.equal(w.filter(z=>F(z)&&lower(z)).length,24);
assert.equal(exact(base,[4,5,6],[0,1,2,3,4,5,6,7],8,[9,10],6,lower),66);
const W=enumerate(tail,range(tail.length));
assert.equal(W.length,5412);
assert.deepEqual([W.filter(z=>z.indexOf(1)<z.indexOf(0)).length,W.filter(z=>z.indexOf(1)<z.indexOf(2)).length,W.filter(z=>z[0]===1).length],[2726,2709,1708]);
assert(3*1708<5412&&2*2726>5412&&2*2709>5412);
let seed=199470, total=0;
const R=n=>Math.floor((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296*n);
for(let k=0;k<400;k++){
 const t=1+R(4), al=t+R(2),bl=1+R(2),cl=1+R(2),
       lo=range(al+bl+cl), a=lo.at(-1), b=a+1, hi=range(2+R(4)).map(i=>b+1+i);
 const ch=[...Array(al-1).fill(0),...Array(bl).fill(1),...Array(cl).fill(2),0,1,...hi.map((_,i)=>i%3)],
       d=Array(ch.length).fill(0), run=[...range(t-1).map(i=>al-t+i),a],
       bu=al+bl-2, cu=a-1;
 for(let i=0;i<a;i++)for(let j=0;j<i;j++)if(ch[i]===ch[j]||R(8)<2)d[i]|=1<<j;
 d[a]=(1<<a)-1;
 for(let j=0;j<a;j++)if(!run.includes(j)&&(ch[j]===1||R(4)===0)&&!run.some(x=>d[j]&(1<<x)))d[b]|=1<<j;
 for(const i of hi)for(let j=0;j<i;j++)if(j<=a||ch[j]===ch[i]||R(7)===0)d[i]|=1<<j;
 for(let i=0;i<d.length;i++)for(let j=i-1;j>=0;j--)if(d[i]&(1<<j))d[i]|=d[j];
 // Make the bottom guard use these chains' actual last vertices.
 // Lower-only vertices that are incomparable with b can occur in either slot.
 if(run.some(x=>d[b]&(1<<x))) continue;
 total+=exact(d,run,lo,b,hi,a,v=>v.indexOf(bu)<v.indexOf(run[0])&&v.indexOf(cu)<v.indexOf(run[0]));
}
console.log(JSON.stringify({separatorExtensions:total+66,tailExtensions:W.length}));
