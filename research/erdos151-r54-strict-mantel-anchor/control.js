'use strict';
const assert=require('node:assert/strict');
function enough(s,A,refined) {
 for (const active of [0,1]) for(let p=active;p<=7+active;p++){
  if(refined&&active&&p<3)continue;
  const k=s-p,j=active?9-p:0;
  const M=active?p-1+Math.floor((p-1)**2/4)-(refined?1:0):Math.floor(p*p/4);
  const H=Math.max(0,2*j,8*p-k+A-2*M);
  const margin=27*k+9*H+3*j-32*Math.floor((1188-7*k-H)/2)+16092;
  if(margin<=0)return false;
 }
 return true;
}
const result=[];
for(let s=21;s<=30;s++){
 const min=x=>{for(let a=0;a<=64;a+=2)if(enough(s,a,x))return a;throw Error('threshold');};
 result.push([s,min(false),min(true)]);
}
assert.deepEqual(result,[[21,32,30],[22,28,26],[23,24,22],[24,18,16],[25,14,12],
 [26,10,8],[27,4,2],[28,0,0],[29,0,0],[30,0,0]]);
for(const row of result)console.log(...row);
