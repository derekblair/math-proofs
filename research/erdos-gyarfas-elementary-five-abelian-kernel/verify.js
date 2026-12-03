"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(f,"utf8"));
const A=read("rank-one.json"),local=read("local.json"),all=Object.assign({},...Array.from({length:7},(_,i)=>read("lattice-"+i+".json")));
const dyad=x=>x>=4&&(x&(x-1))===0,range=n=>Array.from({length:n},(_,i)=>i),mod=x=>(x%5+5)%5;
const edges={"T":[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],"B1":[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],"B2":[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]],"KT":[[0,1,-1],[0,2,-1],[2,1,0],[0,3,-1],[3,1,1]],"K":[[0,1,-1],[0,2,-1],[0,3,-1],[1,2,0],[1,3,1],[2,3,2]],"L":[[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[0,1,-1],[5,6,0],[1,2,-1],[6,7,1],[2,3,-1],[7,8,2],[3,4,-1],[8,9,3]],"L5":[[0,6,-1],[1,7,-1],[2,8,-1],[3,9,-1],[4,10,-1],[5,11,-1],[0,1,-1],[6,7,0],[1,2,-1],[7,8,1],[2,3,-1],[8,9,2],[3,4,-1],[9,10,3],[4,5,-1],[10,11,4]]},types={"k4":[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],"k33":[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]],"tri":[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,4],[2,5]],"cube":[[0,1],[1,2],[2,3],[3,0],[4,5],[5,6],[6,7],[7,4],[0,4],[1,5],[2,6],[3,7]],"l":[[0,1],[1,2],[2,3],[3,4],[5,6],[6,7],[7,8],[8,9],[0,5],[1,6],[2,7],[3,8],[4,9]],"tetra1":[[0,2],[0,3],[0,4],[4,1],[1,2],[1,3],[2,3]],"penta":[[0,1],[1,2],[2,3],[3,4],[4,0],[5,6],[6,7],[7,8],[8,9],[9,5],[0,5],[1,6],[2,7],[3,8],[4,9]],"petersen":[[0,1],[1,2],[2,3],[3,4],[4,0],[5,7],[7,9],[9,6],[6,8],[8,5],[0,5],[1,6],[2,7],[3,8],[4,9]]};
function graph(name,M){
 const q=5**M.length,n=(1+Math.max(...edges[name].flatMap(e=>e.slice(0,2))))*q,A=range(n).map(()=>[]),E=[];
 for(const[u,v,k]of edges[name])for(let s=0;s<q;s++){
  const y=M.reduce((a,b,j)=>a+5**j*((Math.floor(s/5**j)+(k>=0?b[k]:0))%5),0);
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


const have={K:new Set(),L:new Set()},acc={K:{},L:{}},map=new Map(A.map(z=>[z.name+z.i,z]));
const checkedKeys=new Set();let nodes=0,branches=0,maxWalk=0;
for(const {name,i,M,bar,chart,alias,p,u,lattice,exception} of A){
 const k=name==="K"?3:4;assert(name==="K"||name==="L");
 assert(M.length===1&&M[0].length===k&&M[0].every(z=>0<=z&&z<5&&Number.isInteger(z))&&M[0].find(z=>z!==0)===1);
 const key=M[0].join();assert(!have[name].has(key));have[name].add(key);
 const lab=bar?"barbell":chart?"chart":lattice?"lattice":alias?"alias":"exception";acc[name][lab]=(acc[name][lab]??0)+1;
 if(exception){assert(name==="L"&&!bar&&!chart&&!alias&&!lattice);assert.deepEqual(M,[[1,4,1,4]]);continue;}
 if(alias){
  const target=map.get(alias);assert(target?.lattice&&target.name===name);assert([1,2,3,4].includes(u));
  let f;
  if(name==="L"){assert.equal(p,"reverse");f=M[0].slice().reverse();}
  else{
   assert.deepEqual([...p].sort(),[0,1,2,3]);
   const v=M[0],z=(i,j)=>i===0||j===0||i===j?0:i>j?-z(j,i):v[i===1?j-2:2];
   f=[[1,2],[1,3],[2,3]].map(([i,j])=>z(p[0],p[i])+z(p[i],p[j])-z(p[0],p[j]));
  }
  assert.deepEqual(f.map(x=>mod(x*u)),target.M[0]);continue;
 }
 const G=graph(name,M);
 if(bar){control(G,bar);continue;}
 if(chart){
  const E=types[chart.type],d=chart.D,O=new Map(),H=new Set();assert(E&&[1,2,4,8].includes(d));assert.equal(chart.paths.length,E.length);
  for(let i=0;i<E.length;i++){const [a,b]=E[i],W=chart.paths[i];assert.equal(W.length,d+1);
   for(const [s,t]of [[a,W[0]],[b,W.at(-1)]]){if(O.has(s))assert.equal(O.get(s),t);else{assert(!H.has(t));O.set(s,t);H.add(t);}}
   for(let j=1;j<W.length;j++){assert(G.D[W[j-1]]?.has(W[j]));if(j<d){assert(!H.has(W[j]));H.add(W[j]);}}
  }
  continue;
 }
 const rows=all[lattice];assert(rows&&!checkedKeys.has(lattice));checkedKeys.add(lattice);
  const B=rows.map(r=>basis(r.T,G.d));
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
  assert(B[j].has(z));const keys=[...diff.keys()];assert.equal(keys.length,next.length);
  for(let i=0;i<keys.length;i++){
   const v=diff.get(keys[i]),k=next[i];assert(Number.isInteger(k)&&B[k]);assert(!B[j].has(v));
   assert(B[k].matches([...B[j].B,v]));branches++;visit(k);
  }
  reach.add(j);active.delete(j);
 }
 visit(0);assert.equal(reach.size,rows.length);nodes+=rows.length;
}


assert.equal(have.K.size,31);assert.equal(have.L.size,156);assert.equal(checkedKeys.size,Object.keys(all).length);assert.equal(acc.L.exception,1);
const gd={};for(const z of local){
 assert(!gd[z.name]);const M=z.name==="L5"?[[1,4,1,4,1]]:[[1,0],[0,1]];
 gd[z.name]=control(graph(z.name,M),z.bar);
}
assert.deepEqual(Object.keys(gd).sort(),["B1","B2","KT","L5","T"]);
console.log(JSON.stringify({rankOne:A.length,certificates:acc,latticeNodes:nodes,branches,maxWalk,localBarbells:gd}));
