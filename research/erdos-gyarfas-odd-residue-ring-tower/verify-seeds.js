"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const B=[1,0,3,4],C=[1,2,5,4];
const dirs=[0,0,0,0,0,1,2,1,2,1,2,1,2,2,3,3,3,3];
const arm=(d)=>{
  const P=d%2?C:B;
  return d<2?P:P.slice().reverse();
};
let V=[1];
for(const d of dirs){
  const W=arm(d);
  if(V.at(-1)!==W[0])V.push(W[0]);
  V.push(...W.slice(1));
}
if(V.at(-1)!==1)V.push(1);
assert.equal(V.length,65);assert.equal(V.at(-1),V[0]);V.pop();
const E=[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]];
function evaluate(W,d){
 let a=0,b=0,c=0;const states=[],seen=new Set();
 for(let i=0;i<W.length;i++){
   const v=W[i],w=W[(i+1)%W.length],S=[v,a,b,...d===2?[c]:[]],key=S.join(",");
   assert(!seen.has(key));seen.add(key);states.push(S);
   const e=E.find(([x,y])=>x===v&&y===w||x===w&&y===v);assert(e);
   const g=e[2]*(e[0]===v?1:-1);
   if(Math.abs(g)===1){c+=b*Math.sign(g);a+=Math.sign(g);}
   if(Math.abs(g)===2)b+=Math.sign(g);
 }
 assert(a===0&&b===0&&(d===1||c===0));
 const cap=Array(d===1?2:3).fill(0);
 for(let i=0;i<W.length;i++)for(let j=0;j<i;j++)if(W[i]===W[j])for(let t=1;t<=cap.length;t++){
   cap[t-1]=Math.max(cap[t-1],Math.abs(states[i][t]-states[j][t]));
 }
 assert(cap.every(x=>x<9));return cap;
}
const degree2=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).filter(x=>x.name==="ladder");
assert.equal(degree2.length,1);assert.equal(degree2[0].W.length,64);
console.log(JSON.stringify({degree1:{length:V.length,bounds:evaluate(V,1)},degree2:{length:64,bounds:evaluate(degree2[0].W,2)}}));
