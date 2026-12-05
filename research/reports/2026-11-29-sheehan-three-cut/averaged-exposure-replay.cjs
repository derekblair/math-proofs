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
let graphs=0, pathChecks=0, cycleChecks=0, matchings=0, maskComparisons=0, localChecks=0, nonzero=0;
function audit({n,E,O}){
 const all=(1<<n)-1, adj=Array.from({length:n},()=>[]), edge=new Map();
 E.forEach(([a,b],i)=>{adj[a].push([b,1<<i]);adj[b].push([a,1<<i]);edge.set(a*n+b,1<<i);edge.set(b*n+a,1<<i);});
 const P=[], H=new Set();
 for(let s=0;s<n;s++){
  function walk(u,V,B){
   if(V===all){
    if(u>s){P.push({u:s,v:u,B});let e=edge.get(s*n+u);if(e)H.add(B|e);}
    return;
   }
   for(let [v,b] of adj[u])if(!(V>>v&1))walk(v,V|1<<v,B|b);
  }
  walk(s,1<<s,0);
 }
 let fixed=0;const odd=[];
 for(const {c,B} of O)if(c.length%2===0){for(let i=0;i<c.length;i+=2)fixed|=B[i];}else{
  const options=[];for(let i=0;i<c.length;i++){
   let match=0;
   for(let j=1;j<c.length;j+=2)match|=B[(i+j)%c.length];
   options.push([match,c[i]]);
  }
  odd.push({c,B,options});
 }
 const D=[];
 function enumerate(i,M,U){if(i===odd.length){D.push([M,U]);return;}for(const [d,v] of odd[i].options)enumerate(i+1,M|d,U|1<<v);}
 enumerate(0,fixed,0);assert(D.length%2);matchings+=D.length;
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
 let lp=0,rp=0,lc=0,rc=0;
 for(const {u,v,B} of P){
  let w=weight(B,[u,v]), direct=0, end=(1<<u)|(1<<v);
  for(const [d,U] of D){if(!(d&B)&&(U&end)===end)direct++;maskComparisons++;}
  assert.equal(w,direct);pathChecks++;if(w&1){lp^=B;nonzero++;}if(direct&1)rp^=B;
 }
 for(const B of H){
  let w=weight(B,[]),direct=0;for(const [d] of D){if(!(B&d))direct++;maskComparisons++;}
  assert.equal(w,direct);cycleChecks++;if(w&1)lc^=B;if(direct&1)rc^=B;
 }
 assert.equal(lp,rp);assert.equal(lc,rc);assert.equal(lp,lc);
 graphs++;
}
for(const L of [[3,3],[3,5],[5,5],[3,3,4],[3,5,4],[3,3,3,3],[5,7],[3,7,4]])for(let i=0;i<6;i++)audit(choose(L));
console.log(JSON.stringify({graphs,pathChecks,cycleChecks,matchings,maskComparisons,localChecks,nonzero}));
