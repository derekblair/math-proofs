
"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const packet=JSON.parse(fs.readFileSync(process.argv[2]??"certificates.json","utf8"));
const baseline=JSON.parse(fs.readFileSync(process.argv[3]??"../erdos-gyarfas-prime-three-central-quotients/charts.json","utf8"));
const id=M=>JSON.stringify(M);
assert.deepEqual(packet.map(x=>id(x.M)).sort(),baseline.remaining.map(id).sort());
const mod=x=>(x%3+3)%3,dyad=x=>x>=4&&(x&(x-1))===0,range=n=>Array.from({length:n},(_,i)=>i);
function graph(M){
 const q=3**M.length,n=10*q,edges=[],A=range(n).map(()=>[]);
 function group(a,b){
  for(let s=0;s<q;s++){
   let z=0;for(let i=0;i<M.length;i++)z+=3**i*mod(Math.floor(s/3**i)%3+(a>=5&&b>=5?M[i][a-5]:0));
   const u=a*q+s,v=b*q+z,j=edges.length;edges.push([u,v]);A[u].push([v,j]);A[v].push([u,j]);
  }
 }
 for(let a=0;a<5;a++)group(a,a+5);
 for(let a=0;a<4;a++){group(a,a+1);group(a+5,a+6);}
 const seen=new Set([0]),tree=new Set(),queue=[0];
 for(let t=0;t<queue.length;t++)for(const [v,j]of A[queue[t]])if(!seen.has(v)){seen.add(v);queue.push(v);tree.add(j);}
 assert.equal(seen.size,n);
 const D=A.map(()=>new Map());let d=0;
 for(let j=0;j<edges.length;j++){const[u,v]=edges[j];const c=tree.has(j)?-1:d++;D[u].set(v,[c,1]);D[v].set(u,[c,-1]);}
 return {D,d,n};
}
const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
function odd(x){x=abs(x);if(x)while(!(x&1n))x>>=1n;return x;}
function det(M){
 if(!M.length)return 1n;
 const A=M.map(x=>x.slice()),l=A.length;let sign=1n,last=1n;
 for(let j=0;j+1<l;j++){
   let p=j;while(p<l&&A[p][j]===0n)p++;
   if(p===l)return 0n;if(p!==j){[A[j],A[p]]=[A[p],A[j]];sign=-sign;}
   const q=A[j][j];
   for(let i=j+1;i<l;i++){for(let k=j+1;k<l;k++){
     const z=A[i][k]*q-A[i][j]*A[j][k];assert(z%last===0n);A[i][k]=z/last;
   }A[i][j]=0n;}last=q;
 }
 return sign*A.at(-1).at(-1);
}
function basis(T,d){
 const B=T.map(row=>{assert(row.length===d&&row.every(Number.isSafeInteger));return row.map(BigInt);});
 const P=B.map(row=>row.findIndex(t=>t!==0n));assert(P.every((x,i)=>x>=0&&(!i||x>P[i-1])));
 const sub=V=>V.map(r=>P.map(j=>r[j])),D=det(sub(B));assert(D!==0n);
 function has(v){
   const sum=Array(d).fill(0n);
   for(let i=0;i<B.length;i++){
    const a=det(sub(B.map((r,j)=>j===i?v:r)));
    if(odd(D/gcd(D,a))!==1n)return false;
    for(let j=0;j<d;j++)sum[j]+=a*B[i][j];
   }
   return sum.every((z,i)=>z===D*v[i]);
 }
 function matches(gens){
   if(gens.length<B.length||!gens.every(has))return false;
   // Under the nonsingular pivot projection, index in the integral span
   // has odd part given by the gcd of all rank-sized maximal minors.
   const S=sub(gens);let g=0n;
   function minors(i,L){if(L.length===B.length){g=gcd(g,det(L));return;}for(let j=i;j<=S.length-(B.length-L.length);j++)minors(j+1,[...L,S[j]]);}
   minors(0,[]);return odd(g)===odd(D);
 }
 return {B,has,matches};
}
function control(M,X){
 const G=graph(M),{x,y,bridge:p}=X;
 const simple=w=>new Set(w).size===w.length&&w.every(v=>Number.isInteger(v)&&v>=0&&v<G.n);
 const way=w=>w.slice(1).every((v,i)=>G.D[w[i]].has(v));
 assert(simple(x)&&simple(y)&&simple(p)&&x.every(u=>!y.includes(u)));
 assert(way(x)&&way(y)&&way(p)&&G.D[x.at(-1)].has(x[0])&&G.D[y.at(-1)].has(y[0]));
 assert(dyad(x.length)&&dyad(y.length)&&x.includes(p[0])&&y.includes(p.at(-1)));
 assert(p.length>=2&&p.slice(1,-1).every(v=>!x.includes(v)&&!y.includes(v)));
 const L=2*(x.length+y.length)+4*(p.length-1);assert(dyad(L));return L;
}
let bar=0,nodes=0,branches=0,maxWalk=0;const kinds={};
for(const {M,bar:X,rows} of packet){
 if(X){const d=control(M,X);kinds[d]=(kinds[d]??0)+1;bar++;maxWalk=Math.max(maxWalk,d);continue;}
 const G=graph(M),B=rows.map(r=>basis(r.T,G.d));
 assert(rows.length&&B[0].B.length===0);const reach=new Set(),active=new Set();
 function visit(j){
  if(reach.has(j))return;assert(!active.has(j));active.add(j);
  const {w,next}=rows[j];assert(dyad(w.length));maxWalk=Math.max(maxWalk,w.length);
  let z=Array(G.d).fill(0n);const seen=new Map(),diff=new Map();
  for(let i=0;i<w.length;i++){
   const u=w[i],v=w[(i+1)%w.length];assert(Number.isInteger(u)&&u>=0&&u<G.n);
   const group=seen.get(u)??[];
   for(const v of group){
    let d=z.map((x,k)=>x-v[k]);const f=d.find(x=>x!==0n);assert(f!==undefined);
    if(f<0n)d=d.map(x=>-x);diff.set(d.join(","),d);
   }
   group.push(z.slice());seen.set(u,group);
   const edge=G.D[u].get(v);assert(edge);const[t,s]=edge;if(t>=0)z[t]+=BigInt(s);
  }
  assert(B[j].has(z));const keys=[...diff.keys()].sort();assert.equal(keys.length,next.length);
  for(let i=0;i<keys.length;i++){
   const v=diff.get(keys[i]),k=next[i];assert(Number.isInteger(k)&&B[k]);assert(!B[j].has(v));
   assert(B[k].matches([...B[j].B,v]));branches++;visit(k);
  }
  reach.add(j);active.delete(j);
 }
 visit(0);assert.equal(reach.size,rows.length);nodes+=rows.length;
}
assert.equal(packet.length,43);assert.equal(bar,38);assert.equal(nodes,244);
console.log(JSON.stringify({profiles:packet.length,barbell:bar,barbellLengths:kinds,collisionNodes:nodes,branches,maxWalk}));
