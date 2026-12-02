"use strict";
// Finite arithmetic and one actual pivot construction for the opposite-arm queues.
const assert=require("node:assert/strict");
let all=0, certified=0, newPartition=0, outside=0;
for(let a=0;a<=9;a++)for(let b=0;b<=9;b++)for(let c=0;c<=9;c++)for(let d=0;d<=9;d++){
 const T=a+b+c+d;
 for(let P=1;P<=a+Math.min(b,c);P++)for(let Q=1;Q<=d+Math.min(b,c);Q++){
  const sign=Math.max(0,P-a)+Math.max(0,Q-d)<=Math.min(b,c);
  for(let u=0;u<=Math.min(P,Q);u++)for(let v=0;v<=Math.min(P,Q);v++){
   all++;
   const r=Math.max(0,u-c),s=Math.max(0,v-b);
   const opposite=r+s<=Math.min(a,d);
   if(T+1<Math.max(P,Q)+u+v){if(!sign&&!opposite)outside++;continue;}
   certified++;
   assert(sign||opposite);
   if(!sign){
    newPartition++;
    assert(r+s<=a&&r+s<=d&&c+r>=u&&b+s>=v);
   }
  }
 }
}
assert.deepEqual([all,certified,newPartition,outside],[16256265,15750728,4979078,88803]);

// For the 50-vertex target, the previous bin test optimizes only over 2 <= k <= 28.
let gapNumerator=Infinity,gapDenominator=1;
for(let k=2;k<=28;k++){
 const width=Math.ceil(32/Math.floor(27/(k-1)));
 const numerator=96*k+1+2*(k-1)*(width-64);
 const denominator=2*(k-1);
 assert(numerator>0);
 if(numerator*gapDenominator<gapNumerator*denominator){
  gapNumerator=numerator;gapDenominator=denominator;
 }
}
assert.deepEqual([gapNumerator,gapDenominator],[1,12]);

// Source and sink at the first center have 16 leaves each. At the second center they have six.
// A0=D0=0, B0=63 and C0=33. The former split fails while the new two queues fit.
const B=Array.from({length:63},(_,i)=>2+i),C=Array.from({length:33},(_,i)=>65+i);
for(let fixture=0;fixture<64;fixture++){
 let seed=100+fixture;
 function randomBit(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;}
 const arcs=Array.from({length:98},()=>new Uint8Array(98));
 for(let i=0;i<98;i++)for(let j=i+1;j<98;j++){
  const forward=i===0&&j===1?true:i===0?j<=64:i===1?j>=65:randomBit();
  arcs[forward?i:j][forward?j:i]=1;
 }
 const used=new Set([0,1]);
 function star(pool,center,size,source){
  const available=pool.filter(v=>!used.has(v));
  const match=(v,u)=>source?arcs[v][u]:arcs[u][v];
  const root=available.find(u=>available.filter(v=>match(u,v)).length>=size);
  assert(root!==undefined);
  assert(source?arcs[root][center]:arcs[center][root]);
  used.add(root);
  for(const leaf of available.filter(v=>match(root,v)).slice(0,size))used.add(leaf);
 }
 star(C,0,16,true);star(C,1,6,false);
 star(B,0,16,false);star(B,1,6,true);
 assert(used.size===50);
}
console.log(JSON.stringify({all,certified,newPartition,outside,oldBinGap:[gapNumerator,gapDenominator],fixtures:64}));

// Four role pools around the category cycle. Each center has the same number of
// source and sink arms. Every arm has L leaves.
let uniformCases=0;
const roleCategories=[[0,3],[0,1],[1,2],[2,3]];
for(let r=1;r<=15;r++)for(let s=1;s<=15;s++)for(let L=1;L<=30;L++){
 const m=r+s,T=4*m*(L+1),P=m*(L+1)+L-1;
 const sizes=[r,s,r,s],queue=sizes.map(k=>k*(L+1)+L-1),mass=sizes.map(k=>k*(L+1));
 assert(T-2*P>=Math.max(...queue)-1);
 for(let first=0;first<4;first++)for(let second=first+1;second<4;second++){
  const adjacent=(second-first)%2===1;
  const j=roleCategories.findIndex(x=>x.includes(first)&&(adjacent?x.includes(second):x[0]===first||x[1]===first));
  const k=roleCategories.findIndex((x,i)=>x.includes(second)&&i!==j&&(adjacent?i%2!==j%2:i%2===j%2));
  assert(j>=0&&k>=0);
  const rest=[0,1,2,3].filter(i=>i!==j&&i!==k);
  if(adjacent)rest.sort((a,b)=>Number(roleCategories[b].includes(first))-Number(roleCategories[a].includes(first)));
  const losses=[ [j,first], [k,second] ];
  for(const role of rest){
   let lost=0;
   for(const [used,category] of losses)if(category===-1
      ?roleCategories[used].some(c=>roleCategories[role].includes(c))
      :roleCategories[role].includes(category))lost+=mass[used];
   assert(P-lost>=queue[role]);
   losses.push([role,-1]);
  }
  uniformCases++;
 }
}
assert.equal(uniformCases,40500);
console.log(JSON.stringify({uniformCases, twoPartitionFailureFixture:{leaves:7,A0:21,B0:11,C0:21,D0:11}}));
