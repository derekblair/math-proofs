'use strict';
const assert=require('node:assert/strict');
const all=n=>Array.from({length:n},(_,i)=>i);
const one=i=>1<<i;
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
function alpha(G){
 let A=0;
 outer:for(let M=0;M<1<<G.length;M++){
  const s=pop(M);if(s<=A)continue;
  for(const i of all(G.length))if((M>>i&1)&&(G[i]&M))continue outer;
  A=s;
 }
 return A;
}
function graph(n,E){
 const G=all(n).map(()=>0);for(const [i,j] of E){G[i]|=one(j);G[j]|=one(i);}return G;
}
let pairs=0;
for(let n=1;n<=6;n++){
 const E=all(n).flatMap(i=>all(n).filter(j=>j>i).map(j=>[i,j]));
 for(let M=0;M<1<<E.length;M++){
  const G=graph(n,E.filter((_,i)=>M>>i&1)), d=G.map(pop);
  const C=d.reduce((s,k)=>s+Math.max(0,k-1),0);
  // Exact rational Caro–Wei and integer rounded merge penalty, independent
  // from brute subset search for alpha. n! is a common denominator.
  const D=all(n).reduce((a,i)=>a*(i+1),1)*6;
  const z=d.reduce((a,k)=>a+D/(k+1),0);
  const a=alpha(G);
  assert(a*D>=z);assert(z>=D*n/2-D*C/6);
  assert(a>=Math.ceil((n-Math.floor(C/3))/2));
  pairs++;
 }
}
let seed=892429;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
let aug=0;
for(let n=1;n<=11;n++)for(let u=0;u<100;u++){
 const m=rand(Math.floor(n/2)+1), M=all(m).map(i=>[2*i,2*i+1]);
 const extras=all(n).flatMap(i=>all(n).filter(j=>j>i&&!M.some(([a,b])=>a===i&&b===j)).map(j=>[i,j])).filter(()=>rand(7)===0);
 const G=graph(n,M.concat(extras)),w=extras.length;
 assert(alpha(G)>=Math.ceil((n-Math.floor(w/2))/2));
 aug++;
}
let exact=0;
for(let n=1;n<=2048;n++)for(let t=0;t<=Math.floor(n/3);t++){
 for(const w of [3*t,3*t+1,3*t+2]){
  assert.equal(t+Math.ceil((n-3*t)/2),Math.ceil((n-Math.floor(w/3))/2));exact++;
 }
}
console.log('all labelled pair graphs, wider matching expansions, exact block tuples:',pairs,aug,exact);
console.log('PASS paid-merge and representative parity controls');
