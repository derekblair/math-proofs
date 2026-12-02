'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const H=[3,4,5,6,10];
// All degree-at-most-two f10 high-link shapes with some edge; entries are (size,edges).
const shape=[[4,1],[5,2],[6,4],[3,1],[4,2],[5,3],[5,4],[2,1],[4,2],[3,2],[4,3],[4,4],[5,5]];
assert.equal(shape.length,13);
let count=0;
for(const [P,d] of shape)for(const i of H)for(const j of H)for(const k of H){
 const rem=[i-P-1,j-P-1,k-2];if(rem.some(u=>u<0))continue;
 const Q=rem.reduce((n,u)=>n+u,0),B=2+d-Q/2;if(Q%2||B<0)continue;
 const by=new Set(),path=[];
 const pairs=[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]];
 function rec(left,start,bud){
  if(!left){
   if(rem.some(u=>u!==0))return;
   for(let cyc=0;cyc<=bud;cyc+=(cyc===0?4:1)){
    if(!Q&&!cyc)continue;
    for(let s=bud-cyc;s>=0;s-=3)by.add(JSON.stringify([path,cyc,s]));
   }
   return;
  }
  for(let t=start;t<6*(bud+1);t++){
   const [a,b]=pairs[t%6];
   rem[a]--;rem[b]--;
   if(rem[a]>=0&&rem[b]>=0){path.push(t);rec(left-1,t,bud-Math.floor(t/6));path.pop();}
   rem[a]++;rem[b]++;
  }
 }
 rec(Q/2,0,B);count+=by.size;
}
assert.equal(count,1830);
const s=fs.readFileSync(0,'utf8');
for(const m of [0,1]){
 assert(s.includes('packet mode '+m+' raw 1830 '));
 assert(s.includes('completion mode '+m+' {"nodes":0,"max":0,"cap":0,"whole":0}'));
 assert(s.includes('Fano flag positive signed typed-completion passes mode '+m));
}
console.log('PASS two-high independent prescribed-endpoint census',count);
