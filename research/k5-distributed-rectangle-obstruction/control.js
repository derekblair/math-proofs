"use strict";
const assert=require('node:assert/strict');
function mul(x,y,k,f){let a=0;while(y){if(y&1)a^=x;x<<=1;if(x>>k)x^=f;y>>=1;}return a;}
let edgeTests=0,lines=0;
for(const [k,f] of [[3,11],[4,19],[5,37],[6,67],[7,131]]){
const q=2**k;for(let x=1;x<q;x++)assert(Array.from({length:q-1},(_,j)=>j+1).some(y=>mul(x,y,k,f)===1));
const seen=Array.from({length:10},()=>new Set());
for(let a=0;a<q;a++)for(let b=0;b<q;b++){const p=Array.from({length:5},(_,s)=>a^mul(s,b,k,f));let e=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const h=p[i]*q+p[j];assert(!seen[e].has(h));seen[e++].add(h);edgeTests++;}lines++;}
assert(seen.every(x=>x.size===q*q));
}
let couplingChecks=0;
for(const F of [2,3,5,7,11,101]){
const mods=x=>(x%F+F)%F;
for(let r=0;r<F;r++)for(const a of [0,1]){
const coupled=r===0?a:r===1?1-a:a;
assert(coupled<=+(mods(a-r)!==0));couplingChecks++;}
}
let constantChecks=0;
for(let k=3;k<=20;k++){const q=2n**BigInt(k),L=BigInt(k+1); const v=q*q/(2n**18n*L);
if(v)assert(2n*20n*q*v*(40n*q*q+v)<=(2n*q)**8n);
assert(8n*v*L*32768n<=q*q);constantChecks++;}
console.log(JSON.stringify({lines,edgeTests,couplingChecks,constantChecks}));
