"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),E={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]};
const packet=JSON.parse(fs.readFileSync(process.argv[2]??"words.json","utf8"));

const mod=(x,n)=>(x%n+n)%n;
function basis(q,k){const d=q-1;if(k<d)return Array.from({length:d},(_,i)=>Number(i===k));return Array(d).fill(-1);}
function rotation(q,a,j){
 const z=Array(q-1).fill(0);for(let k=0;k<a.length;k++)basis(q,mod(j+k,q)).forEach((c,i)=>z[i]+=c*a[k]);return z;
}
function inverse(q,v,j){return [rotation(q,v.map(x=>-x),-j),mod(-j,q)];}
function phases(w){
 const {name,t,swap,W,q}=w,d=q-1,Z=Array(d).fill(0),I=basis(q,0),U=[Z,1],V=[I,t],G=[null,swap?V:U,swap?U:V],L=[];
 let x=Z,j=0;
 for(let i=0;i<W.length;i++){
  const a=W[i],b=W[(i+1)%W.length],e=E[name].find(([x,y])=>a===x&&b===y||a===y&&b===x);if(!e)throw Error("edge");
  L.push([a,j,...x]);if(!e[2])continue;
  let [v,k]=G[e[2]];if(e[0]===a)[v,k]=inverse(q,v,k);
  x=rotation(q,x,k).map((s,i)=>s+v[i]);j=mod(j+k,q);
 }
 if(j||x.some(a=>a))throw Error("closure");return L;
}
function det(M){
 if(M.length===0)return 1;const A=M.map(x=>x.slice()),l=A.length;let sign=1,last=1;
 for(let j=0;j+1<l;j++){
  let k=j;while(k<l&&A[k][j]===0)k++;if(k===l)return 0;if(k!==j){[A[k],A[j]]=[A[j],A[k]];sign=-sign;}
  const d=A[j][j];for(let i=j+1;i<l;i++){for(let k=j+1;k<l;k++)A[i][k]=(A[i][k]*d-A[i][j]*A[j][k])/last;A[i][j]=0;}last=d;
 }
 return sign*A.at(-1).at(-1);
}
function bad(q,P){
 let hi=0;const primes=new Set(),ds=new Set();
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(P[i][0]===P[j][0]&&P[i][1]===P[j][1]){
  const f=P[i].slice(2).map((x,k)=>x-P[j][2+k]);let a=Math.abs(det(f.map((_,k)=>rotation(q,f,k))));
  if(!a)throw Error("phase collision");
  hi=Math.max(hi,a);ds.add(a);for(let p=2;p<=a;p++)if(a%p===0){primes.add(p);while(a%p===0)a/=p;}
 }
 return {hi,primes:[...primes].sort((a,b)=>a-b),norms:[...ds].sort((a,b)=>a-b)};
}

const have=new Set(),lengths={};let sites=0,max=0,pbad=new Set();
for(const w of packet){
 assert.equal(w.q,11);const tag=[w.name,w.t,w.swap,w.exact].join();assert(!have.has(tag));have.add(tag);
 assert([16,32,64,128].includes(w.W.length));
 const P=phases(w),Q=bad(11,P);sites+=P.length;max=Math.max(max,Q.hi);
 lengths[P.length]=(lengths[P.length]??0)+1;
 for(const p of Q.primes){assert(p===11);pbad.add(p);}
 const R=[0,w.swap?w.t:1,w.swap?1:w.t],C=[Array(11).fill(0),Array(11).fill(0)];let j=0;
 for(let i=0;i<w.W.length;i++){
   const a=w.W[i],b=w.W[(i+1)%w.W.length],f=E[w.name].find(([x,y])=>a===x&&b===y||b===x&&a===y);
   assert(f);if(!f[2])continue;const k=f[2],r=R[k];
   if(f[0]===a){C[k-1][j]++;j=mod(j+r,11);}
   else{j=mod(j-r,11);C[k-1][j]--;}
 }
 assert.equal(j,0);for(const R of C){assert(R.every(x=>x===R[0]));if(w.exact)assert(R.every(x=>x===0));}
}
const roster=[];for(const n of ["tetra"])for(let t=0;t<11;t++)for(const swap of [false,true]){
 roster.push([n,t,swap,true].join());
}
assert.deepEqual([...have].sort(),roster.sort());
console.log(JSON.stringify({charts:have.size,phases:sites,largestNorm:max,exceptionalPrimes:[...pbad].sort(),lengths}));
