"use strict";
const need=[0,1,2,4,6,8,10,12];
function partitions(t,k,lo=1){
 if(!k)return t===0?[[]]:[];
 const ans=[];
 for(let x=lo;x*k<=t;x++)for(const a of partitions(t-x,k-1,x))ans.push([x,...a]);
 return ans;
}
function fits(a,s){for(const x of a.slice().sort((a,b)=>b-a)){if(need[x]>s||need[x]===undefined)return false;s-=x;}return true;}
const P=[];
for(let s=1;s<=5;s++){
 const cases=partitions(13-s,6), pool=s<=4?12:8;
 if(cases.some(a=>!fits(a,pool)))throw Error("inward");
 P.push({s,pool,cases:cases.length});
}
if(P.map(a=>a.cases).join(",")!=="11,7,5,3,2")throw Error("partitions");
if(partitions(9,6).some(a=>!fits(a,9)))throw Error("s4 no exit");
for(let k=1;k<=4;k++)if(partitions(4,k).some(a=>!fits([...a,1],6)))throw Error("b≤9 outward");
const B=[];
for(let b=7;b<=13;b++){
 const m=26-b,E=6*b-b*(b-1)/2, exits=Math.min(3,E),pred=m-exits;
 const eligible=exits<=m-12?b:b-Math.floor(E/(m-12+1));
 if((b>=8&&eligible<8)||(b===7&&eligible!==7)||pred-3<8)throw Error("B seats");
 let fallback=null;
 if(b<=9){
  const E4=4*b-b*(b-1)/2,high=m-15;
  fallback={E4,high,seats:b-Math.floor(E4/high)};
  if(fallback.seats<6)throw Error("X fallback");
 }
 B.push({b,m,E,pred,eligible,fallback});
}
if(B.map(a=>a.E).join(",")!=="21,20,18,15,11,6,0")throw Error("exit sum");
console.log(JSON.stringify({P,B},null,2));
