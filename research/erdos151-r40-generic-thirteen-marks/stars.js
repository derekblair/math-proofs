'use strict';
const assert=require('node:assert/strict');
const patterns={
 6:[[0,0,0,1,2,3],[0,0,1,1,2,3]],
 7:[[0,0,0,0,1,2,3],[0,0,0,1,1,2,3],[0,0,1,1,2,2,3]]
};
const counts={};
function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
for(const [d0, rows] of Object.entries(patterns)){
 const d=Number(d0);let controls=0;
 for(const labels of rows)for(let matching=1;matching<4;matching++){
  const ed=[];for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)if(labels[i]!==labels[j])ed.push([i,j]);
  const red=(a,b)=>((a^b)===matching);
  for(let mask=0;mask<1<<ed.length;mask++){
   const adj=Array(d).fill(0);
   for(let i=0;i<ed.length;i++)if(mask>>i&1){const [a,b]=ed[i];adj[a]|=1<<b;adj[b]|=1<<a;}
   if(ed.some(([a,b])=>(adj[a]>>b&1)&&(adj[a]&adj[b])))continue;
   let found=false;
   for(let x=0;x<(1<<d);x++){
    if(pop(x)>4)continue;
    if(ed.every(([a,b])=>!(adj[a]>>b&1)||Boolean(x>>a&1)!==red(labels[a],labels[b])||Boolean(x>>b&1)!==red(labels[a],labels[b]))){found=true;break;}
   }
   assert(found,JSON.stringify({d,labels,matching,mask}));
   controls++;
  }
 }
 counts[d]=controls;
}
assert.deepEqual(counts,{6:12204,7:235899});
console.log(JSON.stringify(counts));
console.log('STAR-CAPS-PASS');
