"use strict";
const assert=require('node:assert/strict');
function bit(n){let c=0;for(;n;n&=n-1)c++;return c;}
function vectors(n){return Array.from({length:4**n},(_,s)=>Array.from({length:n},(_,i)=>s>>(2*i)&3));}
function signatures(k,labels){
 const q=labels.length, unique=new Map();
 for(const free of vectors(k-q)){
  const ds=labels.concat(free), E=[];
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if(j>=q&&ds[i]!==ds[j])
   E.push([i,j,(ds[i]^ds[j])===1]);
  for(let e=0;e<(1<<E.length);e++){
   const G=Array(k).fill(0),L=[];
   for(let a=0;a<E.length;a++)if(e>>a&1){
    const [i,j,t]=E[a];G[i]|=1<<j;G[j]|=1<<i;L.push([i,j,t]);
   }
   if(L.some(([i,j])=>G[i]&G[j]))continue;
   const f=Array(1<<q).fill(99);
   for(let t=0;t<(1<<k);t++)if(L.every(([i,j,r])=>Boolean(t>>i&1)!==r||Boolean(t>>j&1)!==r)){
    const profile=t&((1<<q)-1);
    f[profile]=Math.min(f[profile],bit(t));
   }
   unique.set(f.join(','),f);
  }
 }
 return [...unique.values()];
}
let cases=0,max=0,worst=[];
for(const [k,l] of [[3,3],[2,4],[3,4],[4,4]])for(let q=0;q<=Math.min(k,l);q++)for(const lab of vectors(q)){
 const A=signatures(k,lab), B=signatures(l,lab);let full=(1<<q)-1;
 for(const a of A)for(const b of B){
   let best=99;
   for(let u=0;u<=full;u++)for(let v=0;v<=full;v++){
    if((u&v)===0)best=Math.min(best,a[u]+b[v]+1); // uv red
    if((u|v)===full)best=Math.min(best,a[u]+b[v]); // uv blue
   }
   if(best>max){max=best;worst=[[k,l,q,lab,a,b]];}
   assert(best<=4,JSON.stringify([k,l,q,lab,a,b,best]));
   cases++;
 }
}
assert.equal(cases,13149);assert.equal(max,4);console.log(JSON.stringify({cases,max,worst}));
console.log('ADJACENT-PAIR-CAPS-PASS');
