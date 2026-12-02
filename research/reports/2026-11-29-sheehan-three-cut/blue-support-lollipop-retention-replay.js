'use strict';
// Independent Boolean-cube evaluation and coefficient replay for support parity.
let seed=37404191;function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;}
let fixtures=0,paths=0,deletionChecks=0,coefficients=0;
for(let q=0;q<26;q++){
 const n=[8,10,12][q%3], half=n/2, size=1<<n;
 const shuffled=p=>{const l=Array.from({length:half},(_,i)=>2*i+p);for(let i=half-1;i>0;i--){const j=rnd(i+1);[l[i],l[j]]=[l[j],l[i]];}return l;};
 const b0=shuffled(0),b1=shuffled(1),blocks=q%3===2?[b0.slice(0,3),b0.slice(3),b1]:[b0,b1];
 const s=rnd(n),t=(s+1)%n, bBits=new Map(), adj=Array.from({length:n},()=>[]);
 const k=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
 function edge(a,b,w){adj[a].push([b,w]);adj[b].push([a,w]);}
 for(let a=0;a<n;a++)edge(a,(a+1)%n,0);
 let id=0;
 for(const block of blocks)for(let i=0;i<block.length;i++){const a=block[i],b=block[(i+1)%block.length],w=1<<id++;bBits.set(k(a,b),w);edge(a,b,w);}
 const ps=[];
 function visit(last,used,mask,steps,prev){if(steps===n){ps.push([last,mask,prev]);return;}for(const [v,w] of adj[last])if(!(used&(1<<v)))visit(v,used|(1<<v),mask|w,steps+1,last);}
 visit(t,(1<<s)|(1<<t),0,2,s);paths+=ps.length;
 const cyc=new Uint8Array(size),pf=new Uint8Array(size);
 for(const [z,M,p] of ps){
   const closing=adj[z].find(it=>it[0]===s);if(closing)cyc[M|closing[1]]^=1;
   if(!bBits.get(k(z,p)))pf[M]^=1;
   for(const [,w] of adj[z])if(w&&!(w&M))pf[M|w]^=1;
 }
 for(let i=0;i<size;i++){if(pf[i]!==cyc[i])throw Error('exact coeff');coefficients++;}
 function signedAt(ret){
   let left=0,right=0;
   for(const [z,M] of ps)if(!(M&~ret)){
     const close=adj[z].find(([v,w])=>v===s&&(w===0||(ret&w)!==0));if(close)left^=1;
     const deg=adj[z].filter(([,w])=>w===0||(ret&w)!==0).length;
     if(deg%2===0)right^=1;
   }
   if(left!==right)throw Error('rotation evaluation');return left;
 }
 for(let i=0;i<64;i++){
   const ret=rnd(size);let z=0;for(let m=ret;;m=(m-1)&ret){z^=pf[m];if(m===0)break;}
   if(z!==signedAt(ret))throw Error('subset evaluation');deletionChecks++;
 }
 fixtures++;
}
console.log(JSON.stringify({fixtures,paths,coefficients,deletionChecks}));