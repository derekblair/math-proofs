"use strict";
const cases=[];
for(let p=1;p<=32;p++)for(let q=1;q<=28;q++){
 const h=3*q-2*p,u=3*p-3*q;
 if(h<0||u<0||2*q-p<24||9*q>8*p)continue;
 cases.push([p,q,h,u]);
}
if(JSON.stringify(cases)!==JSON.stringify([[32,28,20,12]]))throw cases;
const rows=[];
for(let c0=0;c0<=28;c0++)for(let c1=0;c0+c1<=28;c1++)for(let c2=0;c0+c1+c2<=28;c2++){
 const c3=28-c0-c1-c2;
 if(c1+2*c2+3*c3!==24||c1+c2<20)continue;
 const S=600-5*c1-8*c2-9*c3,Q=3600-30*c1-26*c2+12*c3;
 const M=[...Array(c0).fill(6),...Array(c1).fill(7),...Array(c2).fill(8),...Array(c3).fill(4)].sort((a,b)=>a-b);
 const U=M.reduce((q,m,i)=>q+i*m,0),margin=S*S-28*Q-56*U;
 if(margin<=0)throw [c0,c1,c2,c3,S,Q,U,margin];
 rows.push([[c0,c1,c2,c3],S,Q,U,margin]);
}
const truth=[[[4,24,0,0],480,2880,2640,1920],[[5,22,1,0],482,2914,2663,1604],[[6,20,2,0],484,2948,2684,1408],[[6,21,0,1],486,2982,2625,5700],[[7,18,3,0],486,2982,2703,1332],[[7,19,1,1],488,3016,2645,5576],[[8,16,4,0],488,3016,2720,1376]];
if(JSON.stringify(rows)!==JSON.stringify(truth))throw rows;
console.log(JSON.stringify({cases,rows}));
