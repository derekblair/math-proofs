"use strict";
const assert=require("node:assert/strict");
const pair=(u,v)=>[u,v].sort((a,b)=>a-b).join(",");
function compute(m,n){
  const A=Array.from({length:m},(_,i)=>i), E=q=>q.map((v,i)=>pair(v,q[(i+1)%q.length]));
  const W=q=>q.map((v,i)=>v+":"+pair(q[(i+q.length-1)%q.length],q[(i+1)%q.length]));
  const ae=E(A),aw=W(A);
  let rows=0, gate=0, improper=0, by={};
  function visit(q){
    if(q.length<n){for(const x of [...A,m+q.length])visit([...q,x]);return;}
    rows++;
    if(new Set(q).size!==n)return;
    if(new Set([...aw,...W(q)]).size!==m+n)return;
    const qe=E(q), adj=Array.from({length:m+n},()=>new Set());
    for(const ae0 of new Set([...ae,...qe])){const [i,j]=ae0.split(",").map(Number);adj[i].add(j);adj[j].add(i);}
    if(adj.some(s=>s.size>3))return;
    gate++;
    const ints=q.filter(x=>x<m);
    if(ints.length<2||ints.length===2&&ae.includes(pair(...ints))&&qe.includes(pair(...ints)))return;
    improper++;
    const dfs=(s,v,path,left)=>left===1?adj[v].has(s):[...adj[v]].some(x=>x>s&&!path.includes(x)&&dfs(s,x,[...path,x],left-1));
    const d=[3,4,8].find(d=>adj.some((_,s)=>dfs(s,s,[s],d)));
    assert.ok(d,JSON.stringify({m,n,q}));
    by[d]=(by[d]||0)+1;
  }
  visit([]);
  return {m,n,rows,gate,improper,by};
}
const result=[compute(5,7),compute(7,5)];
for(const x of result)console.log(JSON.stringify(x));

const hept=Array.from({length:7},(_,i)=>i);
let checked=0;
for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)for(let k=j+1;k<7;k++){
 const sel=[i,j,k];
 const ends=sel.flatMap(x=>[x,(x+1)%7]);
 if(new Set(ends).size!==6)continue;
 const graph=new Set(hept.map(x=>pair(x,(x+1)%7)));
 const arcs=new Map();
 sel.forEach((e,t)=>{
  const mid=[7+3*t,8+3*t,9+3*t];
  arcs.set(e,mid);
  const ring=[e,...mid,(e+1)%7];
  ring.forEach((v,i)=>graph.add(pair(v,ring[(i+1)%5])));
 });
 const out=hept.flatMap(e=>[e,...(arcs.get(e)||[])]);
 assert.equal(out.length,16);assert.equal(new Set(out).size,16);
 assert(out.every((v,i)=>graph.has(pair(v,out[(i+1)%16]))));
 checked++;
}
assert.equal(checked,7);
console.log("7 literal separated-three-side heptagon C16 replacements PASS");
