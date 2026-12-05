'use strict';
const assert=require('node:assert/strict');
let seed=0xf2324561;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let fixtures=0, spanPaths=0, covers=0, markedChecks=0, pairs=0, triples=0, partitions=0, triplesOdd=0;
function audit(n,E){
 const m=E.length, all=(1<<n)-1, adj=Array.from({length:n},()=>[]);
 E.forEach(([a,b],i)=>{adj[a].push([b,1<<i]);adj[b].push([a,1<<i]);});
 const U=Array.from({length:n},(_,i)=>i).filter(i=>!(adj[i].length&1));assert.equal(U.length%2,0);
 const inU=new Set(U), F=new Map();
 for(const u of U){
  function walk(v,V,B){
   if(v>u&&inU.has(v)){if(!F.has(V))F.set(V,[]);F.get(V).push({u,v,B});}
   for(const [w,b] of adj[v])if(!(V>>w&1))walk(w,V|1<<w,B|b);
  }
  walk(u,1<<u,0);
 }
 const P=F.get(all)||[];
 spanPaths+=P.length;
 const list=[];
 for(const [V,ps] of F){
  const W=all^V;
  if(V>=W||!F.has(W))continue;
  for(const p of ps)for(const q of F.get(W))list.push([p,q]);
 }
 covers+=list.length;
 const qmat=Array.from({length:n},()=>Array(n).fill(0)), pi=Array(n).fill(0), pt=Array(n).fill(0), c=Array.from({length:n},()=>Array(n).fill(0)), cMarked=c.map(x=>x.slice());
 const tr=new Map();
 const get=(i,j,l)=>tr.get((Math.min(i,j)*n+Math.max(i,j))*n+l)||0;
 const tog=(i,j,l)=>{let k=(Math.min(i,j)*n+Math.max(i,j))*n+l;tr.set(k,1^(tr.get(k)||0));};
 for(const {u,v,B} of P){qmat[u][v]^=1;qmat[v][u]^=1; pi[u]^=B;pi[v]^=B;pt[u]^=1;pt[v]^=1;}
 for(const [p,q] of list){
   for(const i of [p.u,p.v])for(const j of [q.u,q.v]){
      c[i][j]^=1;c[j][i]^=1;cMarked[i][j]^=p.B|q.B;cMarked[j][i]^=p.B|q.B;
   }
   for(const l of [q.u,q.v])tog(p.u,p.v,l);
   for(const l of [p.u,p.v])tog(q.u,q.v,l);
 }
 for(const i of U){
  assert.equal(pt[i],0); 
  for(const j of U)if(i<j){
   assert.equal(c[i][j],qmat[i][j]);pairs++;
   assert.equal(cMarked[i][j],pi[i]^pi[j]);markedChecks+=m;
   for(const l of U)if(j<l){
    const k=get(i,j,l)^qmat[i][j];
    assert.equal(k,get(i,l,j)^qmat[i][l]);
    assert.equal(k,get(j,l,i)^qmat[j][l]);
    triples++;triplesOdd+=k;
   }
  }
 }
 // Independent literal partition checks of both kinds of marked auxiliary cycles.
 for(let A=0;A<(1<<U.length);A++){
   const a=new Set(U.filter((_,j)=>A>>j&1)), even=(a.size&1)===0;
   let pmark=0, cmark=0, cport=Array(n).fill(0), pport=Array(n).fill(0);
   const crosses=p=>a.has(p.u)!==a.has(p.v);
   for(const p of P)if(crosses(p)){
     pmark^=p.B; pport[a.has(p.u)?p.u:p.v]^=1;
   }
   for(const [p,q] of list)if(crosses(p)&&crosses(q)){
     cmark^=p.B|q.B; cport[a.has(p.u)?p.u:p.v]^=1;cport[a.has(q.u)?q.u:q.v]^=1;
   }
   assert.equal(cmark,even?pmark:0);
   for(const i of a)assert.equal(cport[i],even?pport[i]:0);
   partitions++;
 }
 fixtures++;
}
for(let n=4;n<=6;n+=2){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 for(let s=0;s<1<<E.length;s++)if(n===4||s%29===0)audit(n,E.filter((_,i)=>s>>i&1));
}
for(let z=0;z<160;z++){
 const n=6+2*rng(2), E=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(E.length<22&&rng(100)<48)E.push([i,j]);
 audit(n,E);
}
// all-even cycle is a check against the false claim that every unmarked C_ij vanishes.
assert(triplesOdd>0);
console.log(JSON.stringify({fixtures,spanPaths,covers,markedChecks,pairs,triples,triplesOdd,partitions}));
