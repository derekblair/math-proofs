"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const packet=JSON.parse(fs.readFileSync(process.argv[2]??"atlas.json","utf8"));
const dyad=x=>x>=4&&(x&(x-1))===0,range=n=>Array.from({length:n},(_,i)=>i);
const edges={"L":[[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[0,1,-1],[5,6,0],[1,2,-1],[6,7,1],[2,3,-1],[7,8,2],[3,4,-1],[8,9,3]],"K":[[0,1,-1],[0,2,-1],[0,3,-1],[1,2,0],[1,3,1],[2,3,2]]};
function graph(name,M){
 const q=2**M.length,n=(name==="K"?4:10)*q,A=range(n).map(()=>[]),E=[];
 for(const[u,v,k]of edges[name])for(let s=0;s<q;s++){
  const y=M.reduce((a,b,j)=>a+2**j*((Math.floor(s/2**j)+(k>=0?b[k]:0))%2),0);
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

const have={K:new Set(),L:new Set()},count={K:{},L:{}},acc={K:{},L:{}};let nodes=0,branches=0,maxWalk=0;
for(const {name,M,bar,chart,rows}of packet){
 const k=name==="K"?3:4;assert(name==="K"||name==="L");
 const P=M.map(z=>{assert(z.length===k&&z.every(x=>x===0||x===1));return z.findIndex(x=>x===1);});
 assert(P.every((j,i)=>j>=0&&(!i||j>P[i-1])&&M.every((row,s)=>row[j]===Number(i===s))));
 const key=JSON.stringify(M);assert(!have[name].has(key));have[name].add(key);count[name][M.length]=(count[name][M.length]??0)+1;
 const label=!M.length?"zero":bar?"barbell":chart?"cube":"lattice";
 acc[name][label]=(acc[name][label]??0)+1;
 if(!M.length){assert(!bar&&!chart&&!rows);continue;}
 const G=graph(name,M);
 if(bar){assert(!chart&&!rows);control(G,bar);continue;}
 if(chart){
  assert(!rows&&chart.type==="cube"&&chart.D===1);
  const E=[[0,1],[1,2],[2,3],[3,0],[4,5],[5,6],[6,7],[7,4],[0,4],[1,5],[2,6],[3,7]],P=new Map();
  assert.equal(chart.paths.length,E.length);
  for(let i=0;i<E.length;i++){const [a,b]=E[i],[u,v]=chart.paths[i];assert.equal(chart.paths[i].length,2);
   for(const [s,t]of [[a,u],[b,v]]){if(P.has(s))assert.equal(P.get(s),t);else P.set(s,t);}
   assert(G.D[u]?.has(v));}
  assert.equal(new Set(P.values()).size,8);continue;
 }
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

assert.deepEqual(count,{K:{0:1,1:7,2:7,3:1},L:{0:1,1:15,2:35,3:15,4:1}});
console.log(JSON.stringify({profiles:packet.length,classes:acc,nodes,branches,maxWalk}));
