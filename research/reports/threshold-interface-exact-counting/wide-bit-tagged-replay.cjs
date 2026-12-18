'use strict';
const assert=require('node:assert/strict');
let sd=0xb105481a;
function rnd(n){sd=(Math.imul(sd,1664525)+1013904223)>>>0;return (sd>>>8)%n;}
let fixtures=0,entries=0,signedFactors=0,tries=0;
for(let z=0;z<180;z++){
 const A=2+rnd(11),B=2+rnd(11),K=2+rnd(12),D=8192n,s=rnd(6),M=D*(1n<<BigInt(s+2));
 const row=Array.from({length:A},()=>rnd(K)),col=Array.from({length:B},()=>rnd(K));
 // Genuine disjoint rank-one rectangles per color of a modular label. Add and
 // subtract a signed rank-one piece to use non-Boolean integer factor inputs.
 const R=[],truth=Array.from({length:A},()=>Array(B).fill(0));
 for(let j=0;j<K;j++){
  const agg=[], tags=[];
  for(let a=0;a<K;a++){
   const b=(j+K-a)%K,f=row.map(u=>BigInt(u===a)),g=col.map(u=>BigInt(u===b));
   const c=-2n-BigInt(rnd(30));
   tags.push([f.map(v=>v+c),g],[f.map(()=>-c),g]);signedFactors+=2;
  }
  // Positive scaled count plus signed error bounded by 1/8 unit per row.
  // Decompose entries into separable row indicators and signed column data.
  for(let x=0;x<A;x++){
    const yv=Array.from({length:B},(_,y)=>{
      const count=rnd((1<<s)+1);
      const e=count===0?BigInt(rnd(400)):BigInt(rnd(400)-200);
      if(j===(row[x]+col[y])%K)truth[x][y]=count;
      return D*BigInt(count)+e;
    });
    agg.push([Array.from({length:A},(_,j)=>BigInt(x===j)),yv]);
  }
  for(const [f,g] of tags)for(const [a,b] of agg){
   R.push([f.map((u,k)=>u*a[k]),g.map((v,k)=>v*b[k])]);
  }
 }
 const mod=a=>((a%M)+M)%M;
 for(let x=0;x<A;x++)for(let y=0;y<B;y++){
   const accum=R.reduce((a,[f,g])=>a+mod(f[x])*mod(g[y]),0n);
   const read=mod(accum);assert(read>=0n&&read<M);
   assert.equal((read+D/2n)/D,BigInt(truth[x][y]));entries++;tries+=R.length;
 }
 fixtures++;
}
console.log(JSON.stringify({fixtures,entries,signedFactors,tries}));
