'use strict';
const assert=require('node:assert/strict');
let seed=0x20261205;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function pop(x){let s=0;for(;x;x&=x-1)s++;return s;}
function bits(x){const a=[];for(;x;x&=x-1)a.push(x&-x);return a;}
function graph(n,E){
  const m=E.length, v=(1<<n)-1, all=(1<<m)-1, adj=Array.from({length:n},()=>[]);
  const idx=new Map();
  E.forEach(([a,b],i)=>{const z=1<<i;adj[a].push([b,z]);adj[b].push([a,z]);idx.set(a*n+b,z);idx.set(b*n+a,z);});
  const P=[],H=new Set(),S=new Map();
  for(let start=0;start<n;start++){
    function walk(cur,V,B){
      if(V===v){
        if(cur>start)P.push({u:start,v:cur,B});
        return;
      }
      for(const [t,b] of adj[cur])if(!(V&(1<<t)))walk(t,V|(1<<t),B|b);
    }
    walk(start,1<<start,0);
  }
  const endsOdd=adj.map(r=>r.length&1);
  const B2=[];
  for(const {u,v,B} of P){
    const close=idx.get(u*n+v);if(close&&!((close&B)))H.add(B|close);
    for(const [_,f] of adj[u])if(!(f&B))for(const [__,g] of adj[v])if(!(g&B)&&f!==g){
      const C=B|f|g, D=f|g;
      assert.equal(pop(C),n+1);
      if(!S.has(C))S.set(C,new Set());
      assert(!S.get(C).has(D)); // distinct simple edges: admissible attachment unique
      S.get(C).add(D);
      B2.push([C,D]);
    }
  }
  return {m,all,P,H,S,B2,endsOdd};
}
let graphs=0, paths=0, cycles=0, packets=0, pairs=0, markChecks=0, coeffChecks=0, figs=0, theta=0, bells=0;
function audit(n,E){
  const {m,all,P,H,S,B2,endsOdd}=graph(n,E);
  graphs++;paths+=P.length;cycles+=H.size;packets+=S.size;pairs+=B2.length;
  for(const [C,D] of S){
    const deg=Array(n).fill(0);
    E.forEach(([a,b],i)=>{if(C>>i&1){deg[a]++;deg[b]++;}});
    assert(deg.every(d=>d>=2&&d<=4));
    let nh=deg.filter(d=>d===3).length, nq=deg.filter(d=>d===4).length;
    assert(nh===2&&nq===0||nh===0&&nq===1);
    if(nq===1){assert.equal(D.size,4);figs++;}
    else if(D.size===6)theta++;
    else {assert.equal(D.size,4);bells++;}
    for(const e of bits(C)){
      assert.equal([...D].reduce((a,b)=>a+Number(Boolean(e&b)),0)&1,0);
    }
    assert.equal(D.size&1,0);
    // Independently verify every mark-set coefficient on this packet.
    for(let M=C;;M=(M-1)&C){
      let a=0,b=0;
      for(const d of D){if(!(d&M))a^=1;if((d&M)===d)b^=1;}
      assert.equal(a,b);coeffChecks++;
      if(M===0)break;
    }
  }
  const marks=new Set([0]);
  for(const e of bits(all))marks.add(e);
  for(const e of bits(all))for(const f of bits(all^e))marks.add(e|f);
  for(let i=0;i<60;i++)marks.add(rng(all+1));
  if(m<=10)for(let i=0;i<=all;i++)marks.add(i);
  for(const M of marks){
    let a=0, h=0, b=0;
    for(const {u,v,B} of P)if(!endsOdd[u]&&!endsOdd[v]&&(M&B)===M)a^=1;
    for(const c of H)if((c&M)===M)h^=1;
    for(const [C,D] of B2)if((C&M)===M&&(D&M)===D)b^=1;
    assert.equal(a,(((n-pop(M))&1)&h)^b);markChecks++;
  }
}
for(let n=3;n<=5;n++){
 const A=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)A.push([a,b]);
 for(let m=0;m<(1<<A.length);m++)audit(n,A.filter((_,i)=>(m>>i)&1));
}
for(let z=0;z<160;z++){
 const n=6+rng(4), E=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(E.length<20&&rng(100)<37)E.push([a,b]);
 audit(n,E);
}
console.log(JSON.stringify({graphs,paths,cycles,packets,pairs,markChecks,coeffChecks,figs,theta,bells}));