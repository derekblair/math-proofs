"use strict";
const hits=(l,j)=>[4,8,16].some(k=>2*l-j<=k&&k<=3*l-2*j);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function run(){
 const rows={};
 for(let Q=0;Q<=1;Q++)for(let B6=0;B6<=1;B6++){
  let max=-Infinity,nonnegative=[];
  for(let h4=0;h4<=(B6?2:6);h4++)for(let h5=0;h5<=(B6?0:2-Q);h5++)
  for(let B3=0;B3<=8;B3++)for(let B2=0;B2<=12;B2++)for(let S=0;S<=8;S++)for(let R=0;R<=4;R++){
   if(4*h4+5*h5+2*B2+3*B3+6*B6+3*Q+3*S+5*R>24)continue;
   const h=h4+h5,b=Math.min(2*h4+3*h5,h*B3)+B6*h4;
   const C=14*Q+2*S-2*R-30+h*(h-1)+b;
   max=Math.max(max,C);
   if(C>=0)nonnegative.push([h4,h5,B3,B2,S,R]);
  }
  rows[[Q,B6]]={max,nonnegative};
 }
 if(!eq(Object.values(rows).map(x=>x.max),[0,-18,4,-6]))throw Error("scalar bounds");
 if(!eq(rows["0,0"].nonnegative,[[6,0,0,0,0,0]])||
    !eq(rows["1,0"].nonnegative,[[3,1,1,0,0,0],[4,0,1,0,0,0],[4,0,1,1,0,0],[4,1,0,0,0,0],[5,0,0,0,0,0]]))
  throw Error("relaxed profiles");
 const A=i=>[5,i%5,(i+1)%5],B=i=>[i%5,(i+1)%5,(i+3)%5];
 const C=[A(0),A(1),B(1),B(4),B(2),B(0)];
 if(new Set(C.map(JSON.stringify)).size!==6||!C.every((x,i)=>x.filter(v=>C[(i+1)%6].includes(v)).length===2))
  throw Error("literal equality cycle");
 if(!hits(6,4)||!hits(6,5)||!hits(12,8)||!hits(11,8)||!hits(10,7))throw Error("required lifts");
 if(-12+2*2+2*(3+4)>=7)throw Error("two-square long bound");
 return {rows,equalityCycle:C};
}

console.log(JSON.stringify(run(),null,2));

