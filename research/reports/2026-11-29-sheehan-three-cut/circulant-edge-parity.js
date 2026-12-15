'use strict';
const assert = require('node:assert/strict');
const bit = i => 1n << BigInt(i);
const mod = (x,n) => (x%n+n)%n;
function edgeOf(n,k,e){const a=e%n;return [a,(a+(e<n?1:k))%n];}
function walkAll(n,k){
 const nbr=Array.from({length:n},()=>[]);
 for(let e=0;e<2*n;e++){const [a,b]=edgeOf(n,k,e);nbr[a].push([b,e]);nbr[b].push([a,e]);}
 const paths=new Set();
 function walk(x,seen,first,M){
  if(seen===(1<<n)-1){
   if(first>x)return;
   for(const [y,e] of nbr[x])if(y===0)paths.add(M|bit(e));
   return;
  }
  for(const [y,e] of nbr[x])if(!(seen&(1<<y)))walk(y,seen|(1<<y),first||y,M|bit(e));
 }
 walk(0,1,0,0n);
 return paths;
}
function shift(n,M,h){
 let A=0n;
 for(let e=0;e<2*n;e++)if(M&bit(e))A|=bit(Math.floor(e/n)*n+(e+h)%n);
 return A;
}
function voltageQuotient(n,k,d){
 const N=n/d, adj=Array.from({length:d},()=>[]),A=new Set();
 function expand(M){
  let big=0n;
  for(let e=0;e<2*d;e++)if(M&bit(e))for(let j=0;j<N;j++)
    big|=bit(Math.floor(e/d)*n+e%d+j*d);
  return big;
 }
 for(let e=0;e<2*d;e++){
  const u=e%d,l=e<d?1:k,v=(u+l)%d;
  adj[u].push([v,e,l]);adj[v].push([u,e,-l]);
 }
 function f(x,S,EM,vol){
  if(S===(1<<d)-1){
   for(const [u,e,l] of adj[x])if(u===0&&!(EM&bit(e))){
    assert.equal((vol+l)%d,0);
    if(N===1||Math.abs((vol+l)/d)%2===1)A.add(expand(EM|bit(e)));
   }
   return;
  }
  for(const [u,e,l] of adj[x])if(!(S&(1<<u)))f(u,S|(1<<u),EM|bit(e),vol+l);
 }
 f(0,1,0n,0);
 return A;
}
let orbits=0,voltage=0,pairChecks=0,cutChecks=0,supportChecks=0;
for(const [n,k,expected] of [[8,2,29],[16,2,469],[16,4,649],[16,6,709]]){
 const cycles=walkAll(n,k), red=(1n<<BigInt(n))-1n;
 assert.equal(cycles.size,expected);
 const unseen=new Set(cycles);
 while(unseen.size){
  const start=unseen.values().next().value,orbit=[];
  let M=start;
  do{assert(unseen.delete(M));orbit.push(M);M=shift(n,M,1);}while(M!==start);
  if(start===red){assert.equal(orbit.length,1);continue;}
  assert(orbit.length>1);assert.equal(orbit.reduce((a,b)=>a^b,0n),0n);orbits++;
  for(let e=0;e<2*n;e++){
    const mate=Math.floor(e/n)*n+(e+n/2)%n,mask=bit(e)|bit(mate);
    assert.equal(orbit.filter(x=>(x&mask)===mask).length%2,0);pairChecks++;
  }
 }
 for(let d=1;d<=n;d*=2){
  const fixed=[...cycles].filter(x=>shift(n,x,d)===x), vias=voltageQuotient(n,k,d);
  assert.equal(vias.size,fixed.length);
  for(const z of fixed)assert(vias.has(z));
  voltage+=vias.size;
 }
 // Literal cut check, not the red-interval argument.
 const all=Array.from({length:2*n},(_,e)=>edgeOf(n,k,e));
 for(let S=1;S<(1<<n)-1;S++){
  const T=((1<<n)-1)^S;if(!(S&(S-1))||!(T&(T-1)))continue;
  assert(all.filter(([a,b])=>((S>>a)^(S>>b))&1).length>=6);cutChecks++;
 }
 let g=n,b0=k;while(b0)[g,b0]=[b0,g%b0];
 const bySupport=Array.from({length:1<<g},()=>[]);
 for(const M of cycles){
   let mask=0;
   for(let e=n;e<2*n;e++)if(M&bit(e))mask|=1<<((e-n)%g);
   bySupport[mask].push(M);
 }
 for(let s=0;s<bySupport.length;s++){
  const row=bySupport[s],target=s===0?1:0;
  assert.equal(row.length%2,target);
  for(let e=0;e<n;e++){
    assert.equal(row.filter(x=>x&bit(e)).length%2,target);supportChecks++;
    const mask=bit(e)|bit((e+n/2)%n);
    assert.equal(row.filter(x=>(x&mask)===mask).length%2,target);supportChecks++;
  }
 }
 if(n===16&&k===4){
   assert.equal(bySupport[7].length,16);
   assert.equal(bySupport[7].filter(x=>x&bit(16)).length,5);
 }
 const marks=n===8?[0,1]:k===4?[0,2]:null;
 if(marks){
  const [a,b]=marks,M=bit(a)|bit(b);
  assert.equal([...cycles].filter(x=>(x&M)===M).length,n===8?6:194);
 }
 console.log({n,k,count:cycles.size,red0:[...cycles].filter(x=>x&1n).length,
  blue0:[...cycles].filter(x=>x&bit(n)).length});
}
// A much larger quotient still admits a bounded check when its period is short.
for(const [n,k,d] of [[32,4,4],[64,12,8],[128,20,8],[256,4,8],[512,12,8]]){
 const q=voltageQuotient(n,k,d);
 assert(q.size>0);
 for(const M of q){
   assert.equal(M,shift(n,M,d));const A=Array.from({length:n},()=>[]);
   for(let e=0;e<2*n;e++)if(M&bit(e)){const [a,b]=edgeOf(n,k,e);A[a].push(b);A[b].push(a);}
   assert(A.every(a=>a.length===2));const seen=new Set();
   for(let i=0,from=-1;!seen.has(i);){seen.add(i);const j=A[i].find(x=>x!==from);from=i;i=j;}
   assert.equal(seen.size,n);voltage++;
 }
}
console.log({orbits,voltage,pairChecks,cutChecks,supportChecks});
