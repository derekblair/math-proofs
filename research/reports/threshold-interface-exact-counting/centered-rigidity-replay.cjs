'use strict';
const assert=require('node:assert/strict');
const Q=2400000;
let seed=5432901;
const rng=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>3)%m;};
let scans=0, peak=0, smallStep=0, farStep=0;
for(const M of [1000,1009,1471]){
 const den=Q*M, grid=new Set();
 const add=j=>{if(j>=Q/2000&&2*j<=den)grid.add(j);};
 for(let r=0;r<1700;r++)add(Q/2000+rng(den/2-Q/2000+1));
 for(let d=1;d<=4;d++)for(let k=0;k<=6*d;k++)for(const z of
  [-8000,-3000,-1200,-600,-300,-120,-30,-3,-1,0,1,3,30,120,300,600,1200,3000,8000])add(den*k/(12*d)+z);
 for(const j of grid){
  const cut=Math.floor(den/50000);let hits=0, close=false;
  for(let d=1;d<=4;d++){
    const r=(d*12*j)%den;
    if(Math.min(r,den-r)<=Math.floor(den/25000))close=true;
  }
  if(close)smallStep++;else farStep++;
  for(let u=M;u<2*M;u++){
   const r=((1+12*u)*j)%den;
   if(Math.min(r,den-r)<=cut)hits++;
  }
  assert(100*hits<=21*M);peak=Math.max(peak,hits/M);scans++;
 }
}
function exact(a) {
 let out=[1n];
 for(const w of a){
  const t=Array(out.length+w).fill(0n);for(let s=0;s<out.length;s++){t[s]+=out[s];t[s+w]+=out[s];}out=t;
 }
 return out;
}
let partitions=0, points=0, testedEntries=0, missing=0;
for(let coup=0;coup<8;coup++){
 const n=192, M=19+coup, a=Array.from({length:n},()=>1+12*(M+rng(M))), iz=Array.from({length:n},(_,i)=>i);
 for(let v=0;v<3;v++){
  for(let i=n-1;i>0;i--){const j=rng(i+1);[iz[i],iz[j]]=[iz[j],iz[i]];}
  const h=[64,96,128][v],A=exact(iz.slice(0,h).map(i=>a[i])),B=exact(iz.slice(h).map(i=>a[i]));
  const T=Math.ceil((A.length+B.length-2)/2), lo=Math.floor((A.length-1)/2), d=M*8;
  const r=[];
  for(let t=lo;t<lo+d;t++){
   if(A[t]===0n||B[T-t]===0n){missing++;continue;}
   r.push(t);points+=2;
  }
  assert(r.length>=d/3);
  for(const i of r)for(const j of r){assert.equal(i+(T-j)>=T,i>=j);testedEntries++;}
  partitions++;
 }
}
console.log({scans,peak,smallStep,farStep,partitions,points,missing,testedEntries});
