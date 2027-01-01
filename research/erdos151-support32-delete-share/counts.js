'use strict';
const assert=require('node:assert/strict');
const ladder=[];
for(const [k,H] of [[23,17],[24,11],[25,8]]){
 const E=Math.floor((1166-7*k-H)/2), a=17*k+7*H,b=33*E-15794;
 assert(a>b);ladder.push([k,H,E,a,b]);
}
const e54=Math.floor((1188-7*21)/2);
assert(27*21>32*e54-16092);
let n=0;
for(let f=8;f<=12;f++)for(let p=f-3;p<=9;p++){
 const cases=f===8?[[0,8]]:[[2*(f-8),8],[f-8,12]];
 for(const [A,K] of cases){
  const q=32-p,H=Math.max(8,5*p-2*f-20+K+A);
  assert(ladder.some(([k,h])=>q>=k&&H>=h));
  const l=17*q+7*H, u=33*Math.floor((1166-7*q-H)/2)-15794;
  assert(l>u);n++;
 }
}
assert.equal(n,25);
console.log(JSON.stringify({ladder,R54:[21,e54,27*21,32*e54-16092],controls:n}));
console.log('SUPPORT32-DELETE-SHARE-COUNTS-PASS');
