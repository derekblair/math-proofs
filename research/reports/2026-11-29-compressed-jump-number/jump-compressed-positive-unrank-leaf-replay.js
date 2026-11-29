"use strict";
function binom(L,k){
 if(L<0n||BigInt(k)>L)return 0n;
 let z=1n;for(let j=1;j<=k;j++)z=z*(L-BigInt(j-1))/BigInt(j);return z;
}
function skipped(L,gapLo,x,next){
 return binom(L-gapLo,next+1)-binom(L-1n-x,next+1);
}
function unrankLeaf(L,k,R){
 if(L<1n||k<1||R<0n||R>=binom(L-1n,k-1))throw Error('out of range');
 let lo=1n,W=[];
 for(let next=k-2;next>=0;next--){
   let a=lo,b=L-1n-BigInt(next);
   while(a<b){
    const m=(a+b)>>1n;
    if(skipped(L,lo,m,next)>R)b=m;else a=m+1n;
   }
   R-=skipped(L,lo,a-1n,next);
   W.push(a);lo=a+1n;
 }
 if(R)throw Error('nonempty residue');
 return W;
}
function rankLeaf(L,W){
 let lo=1n,R=0n;
 for(let i=0;i<W.length;i++){
  const x=W[i],next=W.length-1-i;
  if(x<lo||x>L-1n-BigInt(next))throw Error('invalid cut vector');
  R+=skipped(L,lo,x-1n,next);lo=x+1n;
 }
 return R;
}
function* cuts(L,k,lo=1){
 if(!k){yield [];return;}
 for(let x=lo;x<=L-k;x++)for(let rem of cuts(L,k-1,x+1))yield [BigInt(x),...rem];
}
let trials=0,huge=0;
for(let L=1;L<=12;L++)for(let k=1;k<=L;k++){
 let R=0n;for(const expected of cuts(L,k-1)){
  const C=unrankLeaf(BigInt(L),k,R);
  if(String(C)!==String(expected)||rankLeaf(BigInt(L),C)!==R)throw Error('small rank mismatch');
  R++;trials++;
 }
 if(R!==binom(BigInt(L-1),k-1))throw Error('cut cardinality');
}
for(const L of [10n**100n,2n**1024n+65n])for(const k of [1,2,4,9,26]){
 const v=binom(L-1n,k-1);
 for(const R of new Set([0n,v-1n,v/2n,(17n*v)/31n])){
  if(rankLeaf(L,unrankLeaf(L,k,R))!==R)throw Error('huge rank mismatch');
  huge++;
 }
}
console.log(JSON.stringify({trials,huge}));
