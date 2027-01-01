"use strict";
const assert=require("node:assert/strict");
const phi=[60,43,30,18,9,3,0,0],T=[237,222,209,195,182,170,159,149];
for(let d=4;d<=11;d++)assert.equal(d*d+T[d-4],11*d+149+phi[d-4]);
const actual=[];
for(let h=0;h<=7;h++){
 let m=Infinity;
 for(let i=4;i<=11;i++)for(let j=4;j<=11;j++)if(i+j<=15-h)m=Math.min(m,phi[i-4]+phi[j-4]);
 actual.push(m);
 assert(m>=27+9*h+(h>=2?3:0));
}
assert.deepEqual(actual,[27,36,48,60,73,86,103,120]);
function check(s,A,p,active){
 const k=s-p;
 const v=p-(active?1:0);
 const internal=(active?v:0)+Math.floor(v*v/4);
 const wings=active?9-p:0;
 const H=Math.max(0,2*wings,8*p-k-2*internal+A);
 const E=Math.floor((1188-7*k-H)/2);
 const slack=27*k+9*H+3*wings-(32*E-16092);
 return {s,A,p,active,k,internal,wings,H,E,slack};
}
const table=[];
for(let s=21;s<=30;s++)for(let A=0;A<=4*s;A+=2){
 const rows=[];
 for(let p=0;p<=7;p++)rows.push(check(s,A,p,false));
 for(let p=1;p<=8;p++)rows.push(check(s,A,p,true));
 const min=Math.min(...rows.map(r=>r.slack));
 if(min>0){table.push([s,A,min]);break;}
}
assert.deepEqual(table,[[21,32,19],[22,28,33],[23,24,47],[24,18,11],[25,14,25],[26,10,39],[27,4,3],[28,0,17],[29,0,131],[30,0,245]]);
console.log(JSON.stringify({table,actual}));
