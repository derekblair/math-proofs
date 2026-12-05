'use strict';
const assert=require('node:assert/strict');
let seed=0xc463b019;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function shuffle(a){for(let i=a.length-1;i;i--){let j=rng(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
function choose(lengths){
 const n=lengths.reduce((a,b)=>a+b,0), E=Array.from({length:n},(_,i)=>[i,(i+1)%n]), red=new Set(E.map(([u,v])=>Math.min(u,v)*n+Math.max(u,v)));
 for(let trial=0;trial<20000;trial++){
  const p=shuffle(Array.from({length:n},(_,i)=>i)), C=[];let off=0, ok=true;
  for(const l of lengths){const c=p.slice(off,off+l);C.push(c);off+=l;for(let i=0;i<l;i++){const a=c[i],b=c[(i+1)%l];if(red.has(Math.min(a,b)*n+Math.max(a,b)))ok=false;}}
  if(ok){const F=E.slice(), O=[];for(const c of C){
   const B=[];for(let i=0;i<c.length;i++){B.push(1<<F.length);F.push([c[i],c[(i+1)%c.length]]);}
   O.push({c,B});
  } return {n,E:F,O};}
 }
 throw Error("fixture");
}

let graphs=0, fullPaths=0, candidateCovers=0, activeCovers=0, pairs=0, triples=0, marks=0, localChecks=0;
function audit({n,E,O}){
 const all=(1<<n)-1, adj=Array.from({length:n},()=>[]);
 E.forEach(([a,b],i)=>{adj[a].push([b,1<<i]);adj[b].push([a,1<<i]);});
 let fixed=0;const odd=[];
 for(const {c,B} of O)if(c.length%2===0){for(let i=0;i<c.length;i+=2)fixed|=B[i];}else{
  const options=[];for(let i=0;i<c.length;i++){
   let match=0;for(let j=1;j<c.length;j+=2)match|=B[(i+j)%c.length];options.push([match,c[i]]);
  } odd.push({c,B,options});
 }
 const U=odd.flatMap(o=>o.c), group=new Map();odd.forEach((o,i)=>o.c.forEach(v=>group.set(v,i)));
 function weight(B,ends){
  if(fixed&B)return 0;
  let Ecnt=0,w=1;
  for(const {c,B:F,options} of odd){
   const end=ends.filter(v=>c.includes(v));Ecnt+=end.length;
   let val=0;
   if(end.length<2){
    const banned=F.map(f=>Boolean(f&B));
    if(banned.every(x=>!x))val=end.length?1:c.length;
    else {
     const components=[];
     for(let i=0;i<c.length;i++)if(banned[i]){
      let j=(i+1)%c.length;const comp=[];
      for(;;){comp.push(c[j]);if(banned[j])break;j=(j+1)%c.length;}
      if(comp.length%2)components.push(comp);
     }
     if(components.length===1){
      const opts=components[0].filter((_,i)=>i%2===0);
      val=end.length?Number(opts.includes(end[0])):opts.length;
     }
    }
   }
   const direct=end.length>1?0:options.filter(([d,u])=>!(d&B)&&(!end.length||u===end[0])).length;
   assert.equal(val,direct);localChecks++;w*=val;
  }
  if(Ecnt!==ends.length)return 0;
  return w;
 }

 const allPaths=new Map();
 for(const u of U){
  function walk(v,V,B){
    if(v>u&&group.has(v)&&group.get(v)!==group.get(u)){
      if(!allPaths.has(V))allPaths.set(V,[]);
      allPaths.get(V).push({u,v,B});
    }
    for(const [w,b] of adj[v])if(!(V>>w&1))walk(w,V|1<<w,B|b);
  }
  walk(u,1<<u,0);
 }
 const P=allPaths.get(all)||[];fullPaths+=P.length;
 const pm=new Map(),rhs=new Map(),cm=new Map(),cmark=new Map(),tp=new Map(),tc=new Map();
 const k2=(i,j)=>Math.min(i,j)*n+Math.max(i,j), k3=(i,j,l)=>k2(i,j)*n+l;
 const toggle=(map,k,x)=>map.set(k,x^(map.get(k)||0)), get=(map,k)=>map.get(k)||0;
 for(const {u,v,B} of P){
  if(weight(B,[u,v])&1)toggle(pm,k2(u,v),1);
  for(const j of U)if(group.get(j)!==group.get(u)&&group.get(j)!==group.get(v)){
   if(weight(B,[u,v,j])&1){toggle(rhs,k2(u,j),B);toggle(rhs,k2(v,j),B);toggle(tp,k3(u,v,j),1);}
  }
 }
 for(const [V,ps] of allPaths){
  const W=all^V;if(V>=W||!allPaths.has(W))continue;
  for(const p of ps)for(const q of allPaths.get(W)){
   const ends=[p.u,p.v,q.u,q.v], groups=new Set(ends.map(i=>group.get(i)));
   if(groups.size!==4)continue;
   candidateCovers++;
   const B=p.B|q.B;
   if(!(weight(B,ends)&1))continue;
   activeCovers++;
   for(const i of [p.u,p.v])for(const j of [q.u,q.v]){toggle(cm,k2(i,j),1);toggle(cmark,k2(i,j),B);}
   for(const l of [q.u,q.v])toggle(tc,k3(p.u,p.v,l),1);
   for(const l of [p.u,p.v])toggle(tc,k3(q.u,q.v,l),1);
  }
 }
 for(const i of U)for(const j of U)if(i<j&&group.get(i)!==group.get(j)){
   assert.equal(get(pm,k2(i,j)),get(cm,k2(i,j)));pairs++;
   assert.equal(get(rhs,k2(i,j)),get(cmark,k2(i,j)));marks+=E.length;
   for(const l of U)if(j<l&&group.get(l)!==group.get(i)&&group.get(l)!==group.get(j)){
    const a=get(tp,k3(i,j,l))^get(tc,k3(i,j,l));
    assert.equal(a,get(tp,k3(i,l,j))^get(tc,k3(i,l,j)));
    assert.equal(a,get(tp,k3(j,l,i))^get(tc,k3(j,l,i)));
    triples++;
   }
 }
 graphs++;
}
for(const L of [[3,3],[3,5],[5,5],[3,3,4],[3,3,3,3],[3,3,3,3]])for(let i=0;i<3;i++)audit(choose(L));
assert(activeCovers>0);
console.log(JSON.stringify({graphs,fullPaths,candidateCovers,activeCovers,pairs,triples,marks,localChecks}));
