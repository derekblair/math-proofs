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

let graphs=0,matchings=0,profiles=0,marked=0,endpointMasks=0,pathTerms=0,oneProfiles=0,twoOdd=0;
function audit(n,E){
 const all=(1<<n)-1, adj=Array.from({length:n},()=>[]), incident=Array(n).fill(0);
 E.forEach(([a,b],i)=>{const t=1<<i;adj[a].push([b,t]);adj[b].push([a,t]);incident[a]|=t;incident[b]|=t;});
 assert(adj.every(r=>r.length%2===0));
 const H=new Set(), P=[];
 for(let s=0;s<n;s++){
  function walk(u,V,B){if(V===all){if(u>s){P.push([B,incident[u]|incident[s],(1<<u)|(1<<s)]);const e=adj[u].find(([v])=>v===s);if(e)H.add(B|e[1]);}return;}
  for(const [v,b] of adj[u])if(!(V>>v&1))walk(v,V|1<<v,B|b);}
  walk(s,1<<s,0);
 }
 function allMatch(V,S,unmatched){
  if(V===0){
   matchings++;const A=new Map(),B=new Map(),D=new Map(),C=new Map(),counts=new Map();
   const flip=(m,k,v)=>m.set(k,(m.get(k)||0)^v);
   for(const [b,inc,ends] of P){const R=(b|inc)&S;flip(A,R,b);flip(B,R,1);flip(D,R,ends);pathTerms++;}
   for(const h of H){const r=h&S;flip(C,r,h);flip(counts,r,1);}
   for(let R=S;;R=(R-1)&S){
    profiles++;marked+=E.length;endpointMasks+=n;
    assert.equal(A.get(R)||0,C.get(R)||0);
    assert.equal(B.get(R)||0,0);assert.equal(D.get(R)||0,0);
    if(unmatched===0&&R!==0&&(R&(R-1))===0){assert.equal(counts.get(R)||0,0);oneProfiles++;}
    if(unmatched===0&&R!==0&&(R&(R-1))!==0&&((R&(R-1))&((R&(R-1))-1))===0&&counts.get(R))twoOdd++;
    if(!R)break;
   }
   return;
  }
  const u=Math.log2(V&-V);
  allMatch(V^(1<<u),S,unmatched+1);
  for(const [v,b] of adj[u])if(V>>v&1)allMatch(V^(1<<u)^(1<<v),S|b,unmatched);
 }
 allMatch(all,0,0);graphs++;
}
for(const L of [[3,3],[3,5],[5,5],[3,3,4]])for(let z=0;z<5;z++){const {n,E}=choose(L);audit(n,E);}
for(let n=4;n<=10;n+=2)audit(n,Array.from({length:n},(_,i)=>[i,(i+1)%n]));
assert(twoOdd>0);
console.log(JSON.stringify({graphs,matchings,profiles,marked,endpointMasks,pathTerms,oneProfiles,twoOdd}));
