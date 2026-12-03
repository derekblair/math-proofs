"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const {profiles,local}=JSON.parse(fs.readFileSync(process.argv[2]??"atlas.json","utf8"));
const dyad=x=>x>=4&&(x&(x-1))===0,mod=x=>(x%7+7)%7;
const edges={"T":[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],"B1":[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],"B2":[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]],"KT":[[0,1,-1],[0,2,-1],[2,1,0],[0,3,-1],[3,1,1]],"K":[[0,1,-1],[0,2,-1],[0,3,-1],[1,2,0],[1,3,1],[2,3,2]],"L":[[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[0,1,-1],[5,6,0],[1,2,-1],[6,7,1],[2,3,-1],[7,8,2],[3,4,-1],[8,9,3]]},types={"k4":[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],"k33":[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]],"tri":[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,4],[2,5]],"cube":[[0,1],[1,2],[2,3],[3,0],[4,5],[5,6],[6,7],[7,4],[0,4],[1,5],[2,6],[3,7]],"l":[[0,1],[1,2],[2,3],[3,4],[5,6],[6,7],[7,8],[8,9],[0,5],[1,6],[2,7],[3,8],[4,9]],"tetra1":[[0,2],[0,3],[0,4],[4,1],[1,2],[1,3],[2,3]],"penta":[[0,1],[1,2],[2,3],[3,4],[4,0],[5,6],[6,7],[7,8],[8,9],[9,5],[0,5],[1,6],[2,7],[3,8],[4,9]],"petersen":[[0,1],[1,2],[2,3],[3,4],[4,0],[5,7],[7,9],[9,6],[6,8],[8,5],[0,5],[1,6],[2,7],[3,8],[4,9]]};
function graph(name,M){
 const q=7**M.length,n=(1+Math.max(...edges[name].flatMap(t=>t.slice(0,2))))*q,D=Array.from({length:n},()=>new Map());
 for(const[a,b,k]of edges[name])for(let s=0;s<q;s++){
   const f=M.reduce((u,v,i)=>u+7**i*mod(Math.floor(s/7**i)+(k<0?0:v[k])),0);
   const x=a*q+s,y=b*q+f;D[x].set(y,1);D[y].set(x,1);
 }
 return {D,n};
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


function chart(G,C){
 const E=types[C.type],d=C.D,P=new Map(),used=new Set();
 assert(E&&[1,2,4,8,16,32].includes(d));assert.equal(C.paths.length,E.length);
 for(let i=0;i<E.length;i++){
  const [a,b]=E[i],W=C.paths[i];assert.equal(W.length,d+1);
  for(const [q,x]of [[a,W[0]],[b,W.at(-1)]]){
   if(P.has(q)){assert.equal(P.get(q),x);}else{assert(!used.has(x));used.add(x);P.set(q,x);}
  }
  for(let j=1;j<W.length;j++){assert(G.D[W[j-1]]?.has(W[j]));if(j<W.length-1){assert(!used.has(W[j]));used.add(W[j]);}}
 }
 return used.size;
}
const byId=new Map(profiles.map(v=>[v.name+v.i,v])),have={K:new Set(),L:new Set()},cnt={K:{},L:{}};let phases=0;
for(const x of profiles){
 const {name,i,M,bar,alias,p,u}=x, sz=name==="K"?3:4, m=M[0];
 assert(M.length===1&&m.length===sz&&m.every(t=>Number.isInteger(t)&&t>=0&&t<7)&&m.find(t=>t!==0)===1);
 assert(!have[name].has(m.join()));have[name].add(m.join());
 const kind=alias?"alias":bar?"barbell":"chart";cnt[name][kind]=(cnt[name][kind]??0)+1;
 if(alias){
  const a=byId.get(alias);assert(a&&!a.alias&&a.name===name);assert(u>=1&&u<=6&&Number.isInteger(u));
  let z;
  if(name==="L"){assert.equal(p,"reverse");z=m.slice().reverse();}
  else{
    assert.deepEqual(p.slice().sort(),[0,1,2,3]);
    const g=(i,j)=>i===0||j===0||i===j?0:i>j?-g(j,i):m[i===1?j-2:2];
    z=[[1,2],[1,3],[2,3]].map(([i,j])=>g(p[0],p[i])+g(p[i],p[j])-g(p[0],p[j]));
  }
  assert.deepEqual(z.map(x=>mod(x*u)),a.M[0]);continue;
 }
 const G=graph(name,M);if(bar){control(G,bar);phases+=bar.x.length+bar.y.length+bar.bridge.length-2;}else phases+=chart(G,x.chart);
}
assert.equal(have.K.size,57);assert.equal(have.L.size,400);
const localR={};for(const x of local){
 assert(!localR[x.name]);const G=graph(x.name,[[1,0],[0,1]]);
 localR[x.name]=x.bar?{barbell:control(G,x.bar)}:{chart:x.chart.D,phases:chart(G,x.chart)};
}
assert.deepEqual(Object.keys(localR).sort(),["B1","B2","KT","T"]);
console.log(JSON.stringify({profiles:profiles.length,rankOne:cnt,rankOnePhases:phases,local:localR}));
