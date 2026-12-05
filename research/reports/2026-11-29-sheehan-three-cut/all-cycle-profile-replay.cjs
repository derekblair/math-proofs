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


let graphs=0,matchings=0,profiles=0,coords=0,cycles=0,terms=0;
function audit(n,E){
 const all=(1<<n)-1, adj=Array.from({length:n},()=>[]), incident=Array(n).fill(0), C=[];
 E.forEach(([a,b],i)=>{let t=1<<i;adj[a].push([b,t]);adj[b].push([a,t]);incident[a]|=t;incident[b]|=t;});
 assert(adj.every(r=>r.length%2===0));
 const edgeMask=(1<<E.length)-1;
 for(let s=0;s<n;s++){
  function walk(u,V,B,first,len){
   for(const [v,b] of adj[u]){
    if(v===s&&len>=3&&first<u){
     let inc=0;for(let q=0;q<n;q++)if(!(V>>q&1))inc|=incident[q];
     C.push([B|b,inc]);continue;
    }
    if(v>s&&!(V>>v&1))walk(v,V|1<<v,B|b,len===1?v:first,len+1);
   }
  }
  walk(s,1<<s,0,-1,1);
 }
 cycles+=C.length;
 function allMatch(V,S){
  if(!V){
   const p=new Map();for(const [B,D] of C){const R=(B|D)&S;p.set(R,(p.get(R)||0)^B);terms++;}
   matchings++;
   for(let R=S;;R=(R-1)&S){
    assert.equal(p.get(R)||0,R===S?edgeMask:0);
    profiles++;coords+=E.length;if(!R)break;
   }
   return;
  }
  const u=Math.log2(V&-V);
  allMatch(V^1<<u,S);
  for(const [v,b] of adj[u])if(V>>v&1)allMatch(V^(1<<u)^(1<<v),S|b);
 }
 allMatch(all,0);graphs++;
}
for(const L of [[3,3],[3,5],[5,5],[3,3,4]])for(let z=0;z<4;z++){const {n,E}=choose(L);audit(n,E);}
for(let n=4;n<=9;n++)audit(n,Array.from({length:n},(_,i)=>[i,(i+1)%n]));
// Eulerian disconnected fixture, and odd-order five-vertex complete graph.
audit(6,[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3]]);
audit(5,Array.from({length:5},(_,i)=>Array.from({length:5-i-1},(_,j)=>[i,i+j+1])).flat());
console.log(JSON.stringify({graphs,cycles,matchings,profiles,coords,terms}));
