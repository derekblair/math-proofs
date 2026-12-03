"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const packet=JSON.parse(fs.readFileSync(process.argv[2]??"atlas.json","utf8"));
const dyad=x=>x>=4&&(x&(x-1))===0,range=n=>Array.from({length:n},(_,i)=>i);
const edges={"L":[[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[0,1,-1],[5,6,0],[1,2,-1],[6,7,1],[2,3,-1],[7,8,2],[3,4,-1],[8,9,3]],"K":[[0,1,-1],[0,2,-1],[0,3,-1],[1,2,0],[1,3,1],[2,3,2]]};
function graph(name,M){
 const q=3**M.length,n=(name==="K"?4:10)*q,A=range(n).map(()=>[]),E=[];
 for(const[u,v,k]of edges[name])for(let s=0;s<q;s++){
  const y=M.reduce((a,b,j)=>a+3**j*((Math.floor(s/3**j)+(k>=0?b[k]:0))%3),0);
  const x=u*q+s,z=v*q+y,i=E.length;E.push([x,z]);A[x].push([z,i]);A[z].push([x,i]);
 }
 const seen=new Set([0]),queue=[0],tree=new Set();
 for(let i=0;i<queue.length;i++)for(const [w,j]of A[queue[i]])if(!seen.has(w)){seen.add(w);queue.push(w);tree.add(j);}
 assert.equal(seen.size,n);
 const D=range(n).map(()=>new Map());let d=0;
 for(let i=0;i<E.length;i++){const[x,y]=E[i],v=tree.has(i)?-1:d++;D[x].set(y,[v,1]);D[y].set(x,[v,-1]);}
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
function control(G,X){
 const {x,y,bridge:p}=X;
 const simple=w=>new Set(w).size===w.length&&w.every(v=>Number.isInteger(v)&&v>=0&&v<G.n);
 const way=w=>w.slice(1).every((v,i)=>G.D[w[i]].has(v));
 assert(simple(x)&&simple(y)&&simple(p)&&x.every(u=>!y.includes(u)));
 assert(way(x)&&way(y)&&way(p)&&G.D[x.at(-1)].has(x[0])&&G.D[y.at(-1)].has(y[0]));
 assert(dyad(x.length)&&dyad(y.length)&&x.includes(p[0])&&y.includes(p.at(-1)));
 assert(p.length>=2&&p.slice(1,-1).every(v=>!x.includes(v)&&!y.includes(v)));
 const L=2*(x.length+y.length)+4*(p.length-1);assert(dyad(L));return L;
}


const E={
 tetra1:[[0,2],[0,3],[0,4],[4,1],[1,2],[1,3],[2,3]],
 k33:[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]],
 tri:[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,4],[2,5]]
};
const have=new Set([JSON.stringify([])]),cnt={0:1},types={};let bars=0;
for(const {M,bar,chart}of packet){
 const I=M.map(row=>{assert(row.length===3&&row.every(x=>[0,1,2].includes(x)));return row.findIndex(x=>x!==0);});
 assert(I.every((j,i)=>j>=0&&(!i||j>I[i-1])&&M.every((r,k)=>r[j]===Number(i===k))));
 const key=JSON.stringify(M);assert(!have.has(key));have.add(key);cnt[M.length]=(cnt[M.length]??0)+1;
 const G=graph("K",M);if(bar){assert(!chart);control(G,bar);bars++;continue;}
 const S=E[chart.type],d=chart.D,loc=new Map(),all=new Set();assert(S&&[2,4,8].includes(d));
 assert.equal(chart.paths.length,S.length);
 for(let j=0;j<S.length;j++){
  const[a,b]=S[j],W=chart.paths[j];assert.equal(W.length,d+1);
  for(const [s,t]of [[a,W[0]],[b,W.at(-1)]]){if(loc.has(s))assert.equal(loc.get(s),t);else{assert(!all.has(t));loc.set(s,t);all.add(t);}}
  for(let i=1;i<W.length;i++){assert(G.D[W[i-1]]?.has(W[i]));if(i<W.length-1){assert(!all.has(W[i]));all.add(W[i]);}}
 }
 types[chart.type]=(types[chart.type]??0)+1;
}
assert.deepEqual(cnt,{0:1,1:13,2:13,3:1});
console.log(JSON.stringify({profiles:have.size,barbells:bars,subdivisions:types}));
