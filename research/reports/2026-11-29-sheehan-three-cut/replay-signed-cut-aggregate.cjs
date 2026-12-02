"use strict";
let graphs=0, checks=0, yes=0,candidates=0;
function test(L,R){
 const M=L*R, ids=[...Array(M).keys()];
 function solve(E,n,flip=-1){
  const adj=Array.from({length:n},()=>[]),v=Array(n).fill(-1);
  E.forEach(([x,y,b],i)=>{let d=b^+(i===flip);adj[x].push([y,d]);adj[y].push([x,d])});
  let c=0;
  for(let u=0;u<n;u++)if(v[u]<0){c++;let q=[u];v[u]=0;for(let j=0;j<q.length;j++)for(const [w,d] of adj[q[j]]){
    const e=v[q[j]]^d;if(v[w]<0){v[w]=e;q.push(w)}else if(v[w]!==e)return false;
  }}
  return c===1;
 }
 for(let cfg=0;cfg<1<<(2*M);cfg++){
  const E=[];for(const i of ids)for(const b of [0,1])if(cfg>>(2*i+b)&1)E.push([Math.floor(i/R),L+i%R,b]);
  let accum=0;
  for(let d=1;d<1<<E.length;d++){
   if(solve(E.filter((_,i)=>d>>i&1),L+R)){accum^=d;candidates++;}
  }
  for(let j=0;j<E.length;j++){const pred=solve(E,L+R,j);if(Boolean(accum>>j&1)!==pred)throw Error("signed diagnostic");yes+=+pred;checks++;}
  graphs++;
 }
}
test(2,2);test(2,3);
console.log({graphs,checks,yes,candidates});
