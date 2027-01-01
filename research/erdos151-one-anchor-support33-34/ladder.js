'use strict';
const a=require('node:assert/strict');
const tab=[237,222,209,195,182,170,159,149,138];
const modes=[
 [53,10,149,[67,49,35,22,12,5,1,0,0],[17,24,34,44,57,70,84,98,116,134]],
 [54,11,149,[60,43,30,18,9,3,0,0],[27,36,48,60,73,86,103,120]],
 [55,10,170,[42,28,18,9,3,0,0],[27,36,46,56,70,84]],
 [56,9,192,[27,16,9,3,0,0],[25,32,43,54]]
];
const at={};
for(const [r,p,q,f,pair] of modes){
 const lo=r-50;
 for(let d=lo;d<=11;d++)a.equal(d*d+tab[d-lo],p*d+q+f[d-lo]);
 const exact=[];
 for(let h=0;h<=15-2*lo;h++){
  let b=Infinity;
  for(let d=lo;d<=11;d++)for(let e=lo;e<=11;e++)if(d+e<=15-h)b=Math.min(b,f[d-lo]+f[e-lo]);
  exact.push(b);
 }
 a.deepEqual(exact,pair);at[r]={p,q,pair};
}
const checks=[];
function cap(r,normal,wing,wingcount,k){
 const {p,q,pair}=at[r],H=(k-wingcount)*normal+wing.reduce((x,y)=>x+y,0);
 const penalty=(k-wingcount)*pair[normal]+wing.reduce((x,y)=>x+pair[y],0);
 const E=Math.floor((22*r-7*k-H)/2),upper=(r-2*p)*E-2*r*q;
 a(penalty>upper);checks.push([r,k,H,E,penalty,upper]);
}
cap(53,0,[2,2,2,2],4,25);
cap(53,0,[2,3,3,3],4,24);
cap(53,1,[3,3,3,3],4,21);cap(53,2,[4,4,4,4],4,18);cap(53,3,[5,5,5,5],4,16);
cap(54,0,[2,2,2,2,2],5,19);
cap(56,0,[2,2,2,2,2,2,2],7,10);
a.deepEqual(tab.slice(0,7).map((x,i)=>11*(5+i)+x),[292,288,286,283,281,280,280]);
const E55=[];
for(let e=0;e<=550;e++)if(14*27+6*(46-27)<=35*e-18700)E55.push(e);
a.deepEqual(E55,[549,550]);
for(const e of E55){
 const u=1210-14*7-2*e;
 for(let b=0;b<=u-12;b++){
  const s=82-(56+b),need=560-e-7-b;
  let sup=0;
  if(need<=2)sup=11; // tight: every singleton must adjacently see all positive unmarked deficit
  else sup=Math.floor((u-12-b)/(need-2))*(4+b);
  a(sup<s);
 }
}
console.log(JSON.stringify({checks,E55}));console.log('ONE-ANCHOR-LADDER-PASS');
