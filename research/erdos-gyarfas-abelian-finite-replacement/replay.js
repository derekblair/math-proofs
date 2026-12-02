"use strict";
const assert=require("node:assert/strict");
function* choose(n,r,start=0,I=[]){
 if(!r){yield I;return;}
 for(let i=start;i<=n-r;i++)yield*choose(n,r-1,i+1,[...I,i]);
}
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
function det(A){
 if(!A.length)return 1n;
 return A[0].reduce((s,a,j)=>a===0? s:s+(j%2?-1n:1n)*BigInt(a)*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
}
function indexProfile(rows,d){
 for(let r=Math.min(rows.length,d);r>0;r--){
  let g=0n;
  for(const I of choose(rows.length,r))for(const J of choose(d,r)){
   g=gcd(g,det(I.map(i=>J.map(j=>rows[i][j]))));
   if(g===1n)return[r,g];
  }
  if(g)return[r,g];
 }
 return[0,1n];
}
const equal=(a,b)=>a[0]===b[0]&&a[1]===b[1];
function* ball(d,D){
 if(!d){yield [];return;}
 for(let v=-D;v<=D;v++)for(const tail of ball(d-1,D-Math.abs(v)))yield[v,...tail];
}
const stats={families:0,membershipChecks:0,maxRank:0,rank:{}};
function test(d,D,L){
 const old=indexProfile(L,d);
 const rank=old[0];
 let best=0n,chosen;
 for(const I of choose(L.length,rank))for(const J of choose(d,rank)){
  const v=abs(det(I.map(i=>J.map(j=>L[i][j]))));
  if(v>best){best=v;chosen=J;}
  // Any independent row subset suffices; maximizing over all also works.
 }
 assert(best>0n);
 const added=Array.from({length:d},(_,j)=>j).filter(j=>!chosen.includes(j)).map(j=>Array.from({length:d},(_,k)=>j===k?D+1:0));
 const K=L.concat(added),target=indexProfile(K,d);
 assert.equal(target[0],d);
 assert(target[1]<=BigInt(D)**BigInt(rank)*BigInt(D+1)**BigInt(d-rank));
 for(const v of ball(d,D)){
  assert.equal(equal(old,indexProfile([...L,v],d)),equal(target,indexProfile([...K,v],d)));
  stats.membershipChecks++;
 }
 stats.families++;stats.maxRank=Math.max(stats.maxRank,rank);stats.rank[rank]=(stats.rank[rank]??0)+1;
}
for(let D=1;D<=4;D++){
 const V=[...ball(2,D)];
 for(const n of [0,1,2])for(const I of choose(V.length,n))test(2,D,I.map(i=>V[i]));
}
let state=0x303300;
const rng=n=>(state=(Math.imul(state,1664525)+1013904223)>>>0)%n;
for(const [d,D,n] of [[1,5,12],[3,3,90],[4,2,80],[5,2,40]]){
 const V=[...ball(d,D)];
 for(let i=0;i<n;i++)test(d,D,Array.from({length:i%(d+2)},()=>V[rng(V.length)]));
}
console.log(JSON.stringify(stats));
