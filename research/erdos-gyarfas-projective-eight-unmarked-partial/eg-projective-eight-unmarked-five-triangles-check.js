"use strict";
const hits=(d,j)=>[4,8,16].some(k=>2*d-j<=k&&k<=3*d-2*j);
const check=(v,m)=>{if(!v)throw Error(m);};
const cap=d=>1+2*(d-9);
const degrees=(m,lambda,start=9)=>{
 if(m===0)return [[]];
 const a=[];
 for(let d=start;d-9<=lambda;d++)
  for(const t of degrees(m-1,lambda-(d-9),d))a.push([d,...t]);
 return a;
};
function run(){
 const uCaps=[];
 for(let d=9;d<=15;d++){
  const js=Array.from({length:9},(_,j)=>j).filter(j=>j<=d&&2*j<=d+3&&!hits(d,j));
  const small=js.filter(j=>!(d===9&&j===6));
  check(small.every(j=>j<=cap(d)),"long face cap");
  uCaps.push([d,js]);
 }
 for(const [d,j] of [[11,7],[11,8],[10,6],[10,7],[8,4],[11,6]])
  check(hits(d,j),"used cycle boundary");
 const high={};
 for(let T=6;T<=8;T++){
  const values=[];
  for(let I=0;I<=2*(8-T);I++)for(let m=0;7*m<=8*T-20+2*I;m++){
   if(3*T-2*I>m*(m-1))continue;
   const pMax=Math.floor((-T+2*m+2*I-2)/3);
   const lam=pMax-(6-3*T+3*m);
   if(lam<0)continue;
   check(m+2*lam<2*T,"at least six triangles");
   values.push({I,m,pMax,lam,capacity:m+2*lam});
  }
  high[T]=values;
 }
 check(48-20+2*2<35&&18-2*2>4*3,"two hexagons with six triangles");
 const qRecords=[];
 for(let I=0;I<=5;I++)for(let m=3;m<=5;m++){
  if(7*m>28+2*I)continue;
  const pMax=Math.floor((2*m+2*I-5)/3), base=-11+3*m;
  for(const A of degrees(m,pMax-base,m===3?10:9)){
   const P=base+A.reduce((v,d)=>v+d-9,0);
   if(P<0||P<Math.ceil(I/2))continue;
   const F=6+P+m;
   const capacity=A.reduce((v,d)=>v+cap(d),0);
   if(capacity<10+Math.ceil(I/2)||Math.max(...A)>=F)continue;
   check(m===3&&F===12&&A.filter(d=>d===11).length===2,"T5 with square residual");
   qRecords.push({I,m,A,P,F,capacity});
  }
 }
 const q0=[{R:"five-U heptagon",m:3,lambda:1,capacity:5,needed:8},
  {R:"light heptagon, no hexagon",m:3,lambda:2,capacity:7,needed:10},
  {R:"light heptagon, no hexagon",m:4,lambda:0,capacity:4,needed:10},
  {R:"four nines, at most one large",m:4,lambda:0,capacity:6,needed:9}];
 for(const x of q0)check(x.capacity<x.needed,"T5 without square capacity");
 check(4*2>3*2,"last hexagon incidence");
 return {uCaps,high,qRecords,q0};
}

console.log(JSON.stringify(run(),null,2));

