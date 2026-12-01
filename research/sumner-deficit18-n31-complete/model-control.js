"use strict";
const fs=require("node:fs"), assert=require("node:assert/strict");
const text=fs.readFileSync(require.resolve("./group-7.js"),"utf8");
const m={exports:{}};
new Function("module","require",text.replace("module.exports={run};","module.exports={run,models};"))(m,x=>{
 assert.equal(x,"./neg-refine.js");return require(x);
});
function pop(x){x=x-(x>>>1&0x55555555);x=(x&0x33333333)+(x>>>2&0x33333333);
 return (((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24);}
for(let h=3;h<=7;h++){
 const V=Array.from({length:h},(_,i)=>i),pairs=[],vars=[];let mandatory=0;
 for(let a=0;a<h;a++)for(let b=a+1;b<h;b++){let bit=1<<pairs.length;pairs.push([a,b]);if(b===a+1)mandatory|=bit;else vars.push(bit);}
 const P=[];
 function permutations(U,seq){
  if(U.length===0){
   const at=seq.map((_,i)=>seq.indexOf(i));
   P.push(pairs.reduce((z,[a,b],j)=>z|(at[a]>at[b]?1<<j:0),0));return;
  }
  for(let i=0;i<U.length;i++)permutations(U.filter((_,j)=>i!==j),[...seq,U[i]]);
 }
 permutations(V,[]);
 const exact=[];
 for(let z=0;z<1<<vars.length;z++){
  let w=mandatory;vars.forEach((b,i)=>{if(z>>i&1)w|=b;});
  const score=pop(w);if(!P.some(v=>pop(w^v)>score))exact.push(w);
 }
 const actual=m.exports.models(h).map(D=>pairs.reduce((w,[a,b],j)=>w|(D.out[a]>>b&1?1<<j:0),0));
 assert.deepEqual(actual.sort((a,b)=>a-b),exact.sort((a,b)=>a-b));
 assert.equal(exact.length,[2,4,17,108,1343][h-3]);
 console.log("h="+h+": "+exact.length+" whole-model words independently agree with direct permutation optimum");
}
