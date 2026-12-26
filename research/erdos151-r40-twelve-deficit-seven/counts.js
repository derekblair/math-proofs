'use strict';
const a=require('node:assert/strict');
const feasible=[];
for(let H=7;H<=60;H++)for(let E=322;E<=330;E++)
 if(156+8*H<=24*E-7600&&2*E<=660-H)feasible.push([H,E,660-2*E-H]);
a.deepEqual(feasible,[[7,326,1],[8,326,0]]);
for(let m=0;m<=150;m++)a(m+Math.floor((326-2*m)/3)<=158);
let cases=0;
function rec(i,lim,As,Hs){
 if(i===12){
  if(lim!==0)return;
  const H=Hs.reduce((x,y)=>x+y,0),A=As.reduce((x,y)=>x+y,0);
  const p=Hs.filter(h=>h>=2).length;
  const Ah=As.reduce((x,y,j)=>x+(Hs[j]>=2?y:0),0);
  if(H!==7||A+Ah>4*p-7||(27+A)%2!==0)return;
  const low=Hs.filter((h,j)=>h>=2&&As[j]===0).length;
  if(low>=2){cases++;return;}
  a.equal(p,3);a.equal(low,1);a.equal(A,3);a.equal(Ah,2);
  const dg=Hs.map((h,j)=>5+2*As[j]-h).sort((a,b)=>a-b);
  a.deepEqual(dg,[3,...Array(10).fill(5),6]);cases++;return;
 }
 for(let h=0;h<=lim;h++)for(let al=0;al<=Math.min(h,4);al++){
  if(i>0&&(h<Hs[i-1]||h===Hs[i-1]&&al<As[i-1]))continue;
  rec(i+1,lim-h,As.concat(al),Hs.concat(h));
 }
}
rec(0,7,[],[]);a(cases>0);
a(148+Math.floor((30-3-5)/3)+3+1<161);
console.log(JSON.stringify({feasible,profiles:cases}));console.log('R40-TWELVE-H7-PASS');
