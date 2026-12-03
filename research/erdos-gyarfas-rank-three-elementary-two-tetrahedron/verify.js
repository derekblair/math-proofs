"use strict";
const a=require("node:assert/strict"),E=new Set();
for(let s=0;s<8;s++)for(const[u,v,g]of [[0,1,0],[0,2,0],[0,3,0],[1,2,1],[1,3,2],[2,3,4]]){
const i=4*s+u,j=4*(s^g)+v;E.add(i+":"+j);E.add(j+":"+i);}
const B=[0,7,24,31],P=[[0,1,6,4,7],[0,2,19,25,24],[0,3,9,14,31],[7,13,10,27,24],[7,22,20,21,31],[24,26,29,28,31]],S=new Set(B);
let k=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const p=P[k++];a.equal(p.length,5);a.equal(p[0],B[i]);a.equal(p[4],B[j]);for(let i=1;i<5;i++)a(E.has(p[i-1]+":"+p[i]));for(const x of p.slice(1,4)){a(!S.has(x));S.add(x);}}
console.log(JSON.stringify({branches:B.length,interiors:S.size-B.length,edges:4*P.length}));
