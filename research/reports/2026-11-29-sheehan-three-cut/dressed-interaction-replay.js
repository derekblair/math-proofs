"use strict";
const assert=require("node:assert/strict");
let seed=0x431547ff;
function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;}
function vals(n){return [...Array(1<<n).keys()];}
function dot(a,b){let u=a&b,p=0;while(u){p^=1;u&=u-1;}return p;}
function apply(rows,v){return rows.reduce((u,r,i)=>u|(dot(r,v)<<i),0);}
function mat(r,c,sym){const a=Array(r).fill(0);for(let i=0;i<r;i++)for(let j=0;j<c;j++)if(!sym||j<=i){const b=rand();a[i]|=b<<j;if(sym&&i!==j)a[j]|=b<<i;}return a;}
function rowsOf(a,c){return Array.from({length:c},(_,j)=>a.reduce((v,row,i)=>v|((row>>j&1)<<i),0));}
function complement(rad,m){let all=new Set(rad),basis=[];for(let i=0;i<m;i++){const u=1<<i;if(all.has(u))continue;basis.push(u);for(const v of [...all])all.add(v^u);}return basis;}
function extend(rad,m){let all=new Set([0]),basis=[];for(const u of rad){if(all.has(u))continue;basis.push(u);for(const v of [...all])all.add(v^u);}return basis;}
let pass=0,zero=0,non=0;
for(let m=1;m<=5;m++)for(let n=1;n<=5;n++)for(let t=0;t<160;t++){
 const A=mat(m,m,true),D=mat(n,n,true),M=mat(m,n,false),MT=rowsOf(M,n);
 const Ar=vals(m).filter(a=>apply(A,a)===0),R=extend(Ar,m),E=complement(Ar,m);
 const createRows=(x,arr)=>arr.map(z=>apply(rowsOf(x,n),z));
 const H=createRows(M,E),W=createRows(M,R),HT=rowsOf(H,n),WT=rowsOf(W,n);
 const A0=E.map(e=>E.reduce((v,f,i)=>v|(dot(e,apply(A,f))<<i),0));
 const IA=Array(1<<E.length);for(const v of vals(E.length))IA[apply(A0,v)]=v;
 const kernelW=vals(n).filter(v=>apply(W,v)===0);
 const kerC=kernelW.filter(v=>{const y=apply(D,v)^apply(HT,IA[apply(H,v)]);return kernelW.every(w=>!dot(w,y));});
 const kerWT=vals(R.length).filter(v=>apply(WT,v)===0);
 let total=0;for(const u of vals(m))for(const v of vals(n))
  if((apply(A,u)^apply(M,v))===0&&(apply(MT,u)^apply(D,v))===0)total++;
 assert.equal(total,kerC.length*kerWT.length);
 if(total===1)non++;else zero++;pass++;
}
console.log(JSON.stringify({pass,zero,non}));
