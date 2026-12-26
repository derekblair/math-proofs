import assert from 'node:assert/strict';
const K=8,N=8*K;
const add=(x,y)=>(((x>>3)+(y>>3))&7)*8+((x^y)&7);
const neg=x=>((-(x>>3))&7)*8+(x&7);
const count=mask=>mask.reduce((s,v)=>s+v,0);
const half=Array.from({length:N},(_,x)=>+(x<32));
const edgeCount=(S,h)=>h.reduce((z,inH,x)=>z+(inH?S.filter(y=>h[add(x,y)]).length:0),0)/2;
let seed=314251001,tests=0,shifts=0,strict=0;
const rand=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(let it=0;it<240;it++){
 const all=Array.from({length:N-1},(_,x)=>x+1);
 for(let k=all.length-1;k;k--){const j=rand()%(k+1);[all[k],all[j]]=[all[j],all[k]]}
 let S=[];
 for(const x of all.slice(0,12+(rand()%36))){
  if(S.includes(x))continue;
  const T=[...new Set([...S,x,neg(x)])];
  if(!T.some(y=>T.some(z=>T.includes(add(y,z)))))S=T;
 }
 const a=S.filter(x=>(x>>3)===0).length,e=S.filter(x=>(x>>3)===4).length;
 const rset=S.filter(x=>(x>>3)===3).map(x=>x&7),r=rset.length;
 if(!r)continue;
 let sum=0,best=Infinity;const old=edgeCount(S,half);
 for(let t=0;t<K;t++){
  const switched=half.slice();
  for(const x of rset){switched[x]=0;switched[32+(x^t)]=1}
  assert.equal(count(switched),N/2);
  const delta=edgeCount(S,switched)-old;
  sum+=delta;best=Math.min(best,delta);shifts++;
 }
 assert.equal(sum,K*r*(e-a)-e*r*r);
 assert(K*best<=sum);tests++;if(best<0)strict++;
}
// Validate the exact margins in the aperiodic-like slice.
const sq=(a,b)=>a*a<2n*b*b;
assert(sq(1131n,800n));
assert(!sq(283n,200n));
const a=2193n,d=3862n,z=3530n,n=10000n;
const margin=2n*d*(a*n-(n-d)*z); // denominator n^3.
const diff=68n*n-175n*d;
assert(100n*175n*margin>83n*diff*n*n); // gain > .83*(68/175-.3862)
console.log(JSON.stringify({tests,shifts,strict}));
