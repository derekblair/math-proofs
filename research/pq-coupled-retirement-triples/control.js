"use strict";
const A=require("node:assert/strict");
const coords=(m,k)=>Array.from({length:k},(_,i)=>i).filter(i=>m>>i&1);
const tuple=(n,k)=>Array.from({length:n**k},(_,a)=>Array.from({length:k},(_,i)=>Math.floor(a/n**i)%n));
const le=(a,b)=>a.every((q,i)=>q<=b[i]);
const pos=(q,n)=>q.reduce((a,x,i)=>a+x*n**i,0);
function graph(r,k,F,brute){
 const n=r+1,S=F.map(f=>coords(f,k)),Q=tuple(n,k),exists=new Set(),edge=[],multi=[];
 const ok=(x,m)=>x.every((z,i)=>z===0||S.some((a,j)=>a.includes(i)&&m[j]===z));
 for(let i=0;i<Q.length;i++){const x=Q[i],m=S.map(a=>Math.min(...a.map(j=>x[j])));if(ok(x,m))exists.add(i);}
 if(brute){
  const reachable=new Set(tuple(n,S.length).map(d=>pos(Array.from({length:k},(_,i)=>Math.max(0,...d.filter((_,j)=>S[j].includes(i)))),n)));
  A.deepEqual([...reachable].sort(),[...exists].sort());
 }
 for(const i of exists){
  const x=Q[i],c=new Map();
  for(const a of S){
   const m=Math.min(...a.map(j=>x[j]));
   if(m===r)continue;
   const bits=a.filter(j=>x[j]===m).reduce((z,j)=>z|1<<j,0),v=pos(x.map((z,j)=>z+(bits>>j&1)),n);
   A.ok(exists.has(v));c.set(bits,v);
  }
  const out=[...c].filter(([bits])=>![...c.keys()].some(s=>s!==bits&&(s&bits)===s));
  if(brute){
   const above=[...exists].filter(j=>i!==j&&le(x,Q[j]));
   const exact=above.filter(j=>!above.some(v=>v!==j&&le(Q[v],Q[j])));
   A.deepEqual(out.map(a=>a[1]).sort(),exact.sort());
  }
  for(const [m,j] of out)if(j!==Q.length-1){edge.push([i,j]);if((m&(m-1))!==0)multi.push([i,j]);}
 }
 const forbidden=new Set();
 for(const [i,j] of multi){
  const [a,b,z]=Q[i], [c,d,u]=Q[j];
  A.equal(a,b);A.equal(c,a+1);A.equal(d,b+1);A.equal(u,z);A.ok(z<=a);
  for(const y of [[c,b,z],[a,d,z]]){const p=pos(y,n);A.ok(!exists.has(p));A.ok(!forbidden.has(p));forbidden.add(p);}
 }
 return [exists.size-1,edge.length,edge.length-exists.size+2,multi.length];
}
const all=[[1],[1,2,3],[1,2,3,4,5,6,7],[2,3,4,5,6,7],[3,4,5,6,7]];
for(let r=1;r<=3;r++)for(let j=0;j<all.length;j++)graph(r,Math.min(j+1,3),all[j],true);
const count=all.map((F,j)=>graph(31,Math.min(j+1,3),F,false));
A.deepEqual(count,[[31,30,0,0],[1023,1982,960,0],[32767,95229,62463,0],[22351,63981,41631,0],[11935,33229,21295,496]]);
const C=Array.from({length:4096},(_,i)=>4095-i).filter(i=>i.toString(2).split("1").length===7).slice(0,512);
const scope=B=>[...new Set(C.map(c=>B.reduce((z,i,j)=>z|((c>>i&1)<<j),0)).filter(Boolean))].sort();
const counts=new Map(),weights=new Map();
for(let m=1;m<4096;m++){
 const B=coords(m,12);if(B.length>3)continue;
 const k=all.findIndex(f=>f.join(",")===scope(B).join(","));
 A.ok(k>=0);
 if(B.length===3){
  counts.set(k,(counts.get(k)||0)+1);
  if(k!==2)A.ok(B.includes(11));
 }
 weights.set(m,count[k][2]);
}
A.deepEqual([2,3,4].map(i=>counts.get(i)),[193,24,3]);
const best={4:Infinity,5:Infinity,6:Infinity};let options=0;
function enumerate(remaining,b,w){
 if(!remaining){if(b in best){best[b]=Math.min(best[b],w);options++;}return;}
 if(b>=6)return;
 const first=remaining&-remaining;
 for(let g=remaining;g;g=(g-1)&remaining)
  if((g&first)&&weights.has(g))enumerate(remaining^g,b+1,w+weights.get(g));
}
enumerate(4095,0,0);
A.deepEqual([best[6],best[5],best[4]],[5760,86638,208684]);
A.deepEqual([best[6],best[5],best[4]].map(x=>32*x),[184320,2772416,6677888]);
console.log("PASS: 15 tiny models checked against literal histories and cover pairs; 496 disjoint tie-intermediate label pairs");
console.log("PASS: 193 / 24 / 3 fixture triple types; graph wraps 62463 / 41631 / 21295");
console.log("PASS: "+options+" exhaustive fixture layouts; 6/5/4 seed raw graph bytes 184320 / 2772416 / 6677888");
