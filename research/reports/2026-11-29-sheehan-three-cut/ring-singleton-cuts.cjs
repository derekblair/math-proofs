"use strict";
const A=require('node:assert/strict');
const next=(i,n)=>(i+1)%n, R=n=>Array.from({length:n},(_,i)=>i);
const key=(a,b)=>a<b?a+':'+b:b+':'+a;
const pairCross=([a,b],[c,d])=>(a<c&&c<b)!==(a<d&&d<b);
function crosses(w,es) {
 const n=w.length,m=Math.max(...w)+1,removed=new Set(es.flat()),eat=Array(n).fill(0),spokes=new Set(),pair=[];
 for(const [i,j] of es) {
  A.equal(w[i],w[next(j,n)]); A.equal(w[j],w[next(i,n)]);
  pair.push([i,next(j,n)],[j,next(i,n)]);
  for(const v of [i,next(i,n),j,next(j,n)]) ++eat[v];
 }
 const back=R(n).filter(i=>eat[i]===2); A(back.length<=1);
 for(const v of R(n)) if(eat[v]===1)spokes.add(v);
 const all=w.flatMap((c,i)=>[[i,next(i,n)],[i,n+c]]);
 const edges=all.filter((_,i)=>i%2===0?!removed.has(i/2):spokes.has((i-1)/2));
 const adj=R(n+m).map(()=>[]);
 for(const [a,b] of edges){adj[a].push(b);adj[b].push(a);}
 A(adj.every((a,i)=>a.length===(i<n&&!back.includes(i)?2:(a.length?2:0))));
 const start=R(n).find(i=>adj[i].length);
 const walk=[start];let v=start,p=-1;
 do {const u=adj[v].find(x=>x!==p);p=v;v=u;if(v!==start)walk.push(v);} while(v!==start);
 A.equal(walk.length,edges.length);
 A.equal(walk.length,new Set(walk).size);
 const N=walk.length, V=new Set(walk), index=new Map(all.map(([a,b],i)=>[key(a,b),i]));
 const core=walk.map((v,i)=>index.get(key(v,walk[next(i,N)])));
 const seen=new Set(core), insert=new Map;
 for(let i=0;i<all.length;i++) if(!seen.has(i)) {
   const v=all[i].find(v=>V.has(v)); A.notEqual(v,undefined);
   if(!insert.has(v))insert.set(v,[]);insert.get(v).push(i);
 }
 const ham=walk.flatMap((v,i)=>[...(insert.get(v)||[]),core[i]]);
 A.equal(ham.length,2*n); A.equal(new Set(ham).size,ham.length);
 A(ham.every((i,j)=>all[i].some(v=>all[ham[next(j,ham.length)]].includes(v))));
 A(ham.some((i,j)=>i%2===1&&ham[next(j,ham.length)]%2===1));
 return back.length;
}
function classify(w) {
 const n=w.length,D=new Map;
 for(let i=0;i<n;i++) {
   const k=w[i]+':'+w[next(i,n)];
   if(w[i]===w[next(i,n)]||D.has(k))return null;
   D.set(k,i);
 }
 const es=[];
 for(const [k,i] of D) {
   const [u,v]=k.split(':');
   const j=D.get(v+':'+u);
   if(j!==undefined&&i<j)es.push([i,j]);
 }
 return [es,D];
}
function forest(w,es,D) {
 const n=w.length,p=es.length, at=new Map;
 es.forEach((e,i)=>e.forEach((j,b)=>at.set(j,[i,b])));
 const stk=[0], pos=[], parents=[], vertices=[[]];
 for(let j=0;j<n;j++){
  pos.push(stk.at(-1));
  if(at.has(j)){
    const [i,b]=at.get(j);
    if(b===0){parents[i]=[stk.at(-1),vertices.length];stk.push(vertices.length);vertices.push([]);}
    else A.equal(stk.pop(),parents[i][1]);
  }
 }
 A.deepEqual(stk,[0]); A.equal(vertices.length,p+1);
 for(let j=0;j<n;j++)vertices[pos[j]].push(j);
 const sector=[], labels=[]; let marked=0;
 const split=vertices.map((list,id)=>{
  const cuts=list.map((j,i)=>at.has(j)?-1:i).filter(i=>i>=0);
  if(!cuts.length){A(list.every(j=>w[j]===w[list[0]]));const q=labels.length;labels.push(w[list[0]]);for(const j of list)sector[j]=q;return 1;}
  ++marked; A(cuts.length>=3);
  for(let t=0;t<cuts.length;t++){
    let i=next(cuts[t],list.length),end=cuts[next(t,cuts.length)];
    const q=labels.length; labels.push(w[next(list[cuts[t]],n)]);
    for(;;i=next(i,list.length)){
       A.equal(w[list[i]],w[next(list[cuts[t]],n)]); sector[list[i]]=q;
       if(i===end)break;
    }
  }
  return cuts.length;
 });
 A.equal(n-2*p,split.reduce((q,k,i)=>q+vertices[i].filter(j=>!at.has(j)).length,0));
 const s=n-2*p; A.equal(labels.length,p+1+s-marked); A(3*marked<=s);
 const root=R(labels.length), parent=u=>root[u]===u?u:(root[u]=parent(root[u]));
 for(const [i,j] of es){
   A.equal(sector[i],sector[next(j,n)]); A.equal(sector[j],sector[next(i,n)]);
   const u=parent(sector[i]),v=parent(sector[j]); A.notEqual(u,v); root[u]=v;
 }
 A.equal(new Set(R(labels.length).map(parent)).size,1+s-marked);
 return split.length;
}
let seed=138769;const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
function sh(a){for(let i=a.length-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
const stats={words:0,clean:0,incident:0,disjoint:0,forest:0,mixedClean:0,M:0};
function test(w){
 ++stats.words; const data=classify(w); if(!data)return; ++stats.clean;
 const [es,D]=data; if(2*es.length<w.length&&es.length)++stats.mixedClean;
 let q=0;
 for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++)if(pairCross(es[i],es[j])){
  ++q; const t=crosses(w,[es[i],es[j]]);
  const [a,b]=es[i].map(i=>w[i]),[c,d]=es[j].map(i=>w[i]);
  const h=[a,b].filter(x=>x===c||x===d).length;
  A.equal(t,h);++stats[h?'incident':'disjoint'];
 }
 stats.M=Math.max(q,stats.M);
 if(!q){forest(w,es,D);++stats.forest;}
}
function euler(k, shifts){
 const B=R(k).map(i=>sh(shifts.map(s=>(i+s+k)%k)));
 const st=[0], out=[];
 while(st.length){const q=B[st.at(-1)];if(q.length)st.push(q.pop());else out.push(st.pop());}
 A.equal(out.length,3*k+1);return out.reverse().slice(0,-1);
}
for(let k=4;k<=35;k++)for(let r=0;r<30;r++){
 test(euler(k,[1,-1,2]));
 if(k>=7)test(euler(k,[1,2,3]));
 test(sh(R(k).flatMap(i=>[i,i,i])));
}
// One directed singleton cycle with independent rooted doubled tree
// excursions. Rooted vertices indexed by the residue on the cycle; leaves
// threaded through the next two roots to give cubic star centers.
for(let k=4;k<=34;k++) {
 const w=R(k).flatMap(i=>[i, k+i, i, k+(i+1)%k, i, k+(i+2)%k, i]);
 // These words allow four root occurrences, so only the generic forest
 // step (which does not assume cubic centers) is exercised on them.
 const data=classify(w); A(data); forest(w,...data);
}
A(stats.incident>1000&&stats.disjoint>100&&stats.forest>100);
console.log(JSON.stringify(stats));