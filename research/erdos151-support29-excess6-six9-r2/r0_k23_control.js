'use strict';
const A=require('node:assert/strict');
const rows=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],[112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
const exceptional=[112,224,448,448,385,259,15,30,60];
const p=x=>{let n=0;for(;x;x&=x-1)n++;return n;}, idx=(W,n)=>W.flatMap((s,j)=>p(s)===n?[j]:[]);
const edge=(W,i,j)=>(W[i]>>j)&1;
const I=(W,v)=>v.every((i,j)=>v.slice(j+1).every(k=>!edge(W,i,k)));
function sets(v,n){
 if(n===0)return [[]];
 return v.flatMap((x,i)=>sets(v.slice(i+1),n-1).map(a=>[x,...a]));
}
function kb(W,a,b){
 const M=idx(W,3);
 return sets(M,a).some(x=>I(W,x)&&sets(M.filter(j=>!x.includes(j)),b).some(y=>I(W,y)&&x.every(i=>y.every(j=>edge(W,i,j)))));
}
A(rows.every(W=>!kb(W,2,3)));
A(rows.filter(W=>idx(W,4).length===2).every(W=>!kb(W,1,3)));
A(!kb(exceptional,2,3));A(!kb(exceptional,1,3));
const H=idx(exceptional,4),M=idx(exceptional,3);
A.deepEqual(H,[6,7,8]);A.deepEqual(M,[0,1,2,3,4,5]);
A.deepEqual(M.filter(i=>H.every(j=>edge(exceptional,i,j))),[2,3]);
A.deepEqual(sets(H,2).map(([i,j])=>M.filter(k=>edge(exceptional,i,k)&&edge(exceptional,j,k))),[[1,2,3],[2,3],[2,3,4]]);
A.deepEqual(sets(M,2).filter(([i,j])=>edge(exceptional,i,j)),[[0,4],[0,5],[1,5]]);
console.log('PASS seven degree-eight mid controls, unique degree-nine h3 chart, exact induced P4 and high-pair common slot geometry');
