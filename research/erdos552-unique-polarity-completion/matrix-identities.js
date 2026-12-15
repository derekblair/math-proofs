"use strict";
const assert = require("node:assert/strict");
const at = (n, f) => Array.from({length:n}, (_,i) => f(i));
const mul = (A,B) => at(A.length, i => at(B.length, j => A[i].reduce((v,x,k)=>v+x*B[k][j],0)));
const n=5, I=at(n,i=>i), pairs=I.flatMap(i=>I.filter(j=>i<j).map(j=>[i,j]));
let checks=0, graphs=0;
for(let mask=0;mask<2**pairs.length;mask++){
 const A=at(n,()=>at(n,()=>0));
 pairs.forEach(([i,j],k)=>A[i][j]=A[j][i]=(mask>>k)&1);
 const C=mul(mul(A,A),A);
 for (const u of I){
  const L=I.filter(v=>A[u][v]);
  assert.equal(C[u][u],L.reduce((c,x)=>c+L.filter(y=>A[x][y]).length,0));
  assert.equal(C[u][u]===L.length*(L.length-1),L.every(x=>L.every(y=>x===y||A[x][y])));
  checks+=2;
  for(const v of I)if(v!==u&&!A[u][v]){
   const paths=I.flatMap(x=>I.filter(y=>new Set([u,v,x,y]).size===4&&A[u][x]&&A[x][y]&&A[y][v]));
   assert.equal(C[u][v],paths.length); checks++;
  }
 }
 graphs++;
}
console.log(JSON.stringify({graphs,checks}));
