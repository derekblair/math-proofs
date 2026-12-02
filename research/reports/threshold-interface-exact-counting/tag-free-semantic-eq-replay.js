
"use strict";
const ck=(b,msg)=>{if(!b)throw Error(msg);};
const pop=x=>{let z=0;while(x){x&=x-1;++z;}return z;};
const ps=x=>pop(x)&1;
const sg=x=>(x&1)?-1:1;
let seed=0x3a94f7bc;
const rnd=d=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%d;};
function rank(rows){
 const B=new Map;
 for(let r of rows)while(r){
  const p=31-Math.clz32(r);
  if(!B.has(p)){B.set(p,r);break;}
  r^=B.get(p);
 }
 return B.size;
}
function labels(mask,n){return Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);}
function put(v,L){return L.reduce((m,i,j)=>m|(((v>>j)&1)<<i),0);}
let graphs=0,phaseCells=0,slices=0,grams=0,atoms=0,projectionCells=0,roundCuts=0;
for(let n=3;n<=9;n++)for(let trial=0;trial<8;trial++){
 const G=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd(2))G.push([i,j]);
 if(!G.length)continue;++graphs;
 const w=z=>G.reduce((t,[u,v])=>t+((z>>u)&(z>>v)&1),0);
 const b=Math.ceil(Math.log2(G.length+1)), D=1<<b, T=D-1;
 const Q=(1<<n)*D;
 let dotEq=0,dotGt=0,onesEq=0,onesGt=0,odd=0;
 for(let z=0;z<1<<n;z++){
  const W=w(z);
  odd+=W&1;
  for(let U=0;U<D;U++){
   const h=sg(W+U-T),eq=+(W+U===T),gt=+(W+U>T);
   dotEq+=h*eq;dotGt-=h*gt;onesEq+=eq;onesGt+=gt;
   ck(!eq||h===1,"equality phase align");++phaseCells;
   // 4-bit auxiliary relation with variable multiplicity on equality's support.
   let p=0;for(let A=0;A<16;A++)p+=+(eq&&A<1+(z%16));
   ck(eq?(p>=1&&h*p>=1):p===0,"projection sign");++projectionCells;
  }
 }
 ck(4*odd>=1<<n&&4*odd<=3*(1<<n),"parity density");
 ck(dotEq===onesEq&&dotEq===(1<<n)&&dotGt===odd,"exact correlations");
 ck(4*onesGt===G.length*(1<<n),"monotone mass");
 for(let trial2=0;trial2<5;trial2++){
  let mask=0;
  for(let i=0;i<n+b;i++)if(rnd(2))mask|=1<<i;
  const I=labels(mask,n+b),J=labels(mask^((1<<(n+b))-1),n+b);
  const U=I.filter(i=>i<n),V=J.filter(i=>i<n); if(!U.length||!V.length)continue;
  const t0=I.map(i=>G.reduce((f,[u,v])=>f^(u===i&&V.includes(v)?1<<V.indexOf(v):v===i&&V.includes(u)?1<<V.indexOf(u):0),0));
  const s=rank(t0), n1=1<<I.length,n2=1<<J.length;
  const L=Array.from({length:n1},(_,i)=>put(i,I)),R=Array.from({length:n2},(_,i)=>put(i,J));
  const a=L.map(()=>rnd(4)),c=R.map(()=>rnd(4)),f=L.map(()=>rnd(5)-2),g=R.map(()=>rnd(5)-2);
  let C=0;
  const hy=(x,y)=>{let p=x|y;return sg(w(p&((1<<n)-1))+(p>>n)-T);};
  const rowLabel=i=>t0.reduce((acc,q,j)=>acc^((i>>j)&1?q:0),0);
  // In original (not normalized) matrix W W^T on different quotient fibers is zero;
  // on the same fiber it is n2 times a row-gauge sign.
  for(let i=0;i<n1;i++){
   for(let j=0;j<n2;j++)if(a[i]===c[j])C+=f[i]*g[j]*hy(L[i],R[j]);
   if(i<24)for(let k=0;k<Math.min(n1,24);k++){
    let z=0;
    for(let j=0;j<n2;j++)z+=hy(L[i],R[j])*hy(L[k],R[j]);
    ck(z===(rowLabel(i)===rowLabel(k)?n2*hy(L[i],R[0])*hy(L[k],R[0]):0),"row Gram");++grams;
   }
  }
  ck(new Set(Array.from({length:n1},(_,i)=>rowLabel(i))).size===1<<s,"Walsh fibers");++slices;
  ck(BigInt(C)**2n*(1n<<BigInt(s))<=BigInt(4*n1*n2)**2n,"weighted EQ atom");++atoms;
 }
}
// Exact small cut-rank and induced matching control on the simple Margulis/Gabber-Galil graph.
for(const q of [2,3]){
 const n=q*q;
 const xy=(x,y)=>((x%q+q)%q)*q+(y%q+q)%q;
 const E=new Set;
 for(let x=0;x<q;x++)for(let y=0;y<q;y++)for(const [a,b] of [[x+2*y,y],[x+2*y+1,y],[x,y+2*x],[x,y+2*x+1]]){
  const u=xy(x,y),v=xy(a,b);if(u!==v)E.add(Math.min(u,v)*n+Math.max(u,v));
 }
 for(let M=1;M<(1<<n)-1;M++){
  if(pop(M)<n/3||n-pop(M)<n/3)continue;
  const L=labels(M,n),R=labels(((1<<n)-1)^M,n);
  const A=L.map(u=>R.reduce((z,v,i)=>z|(E.has(Math.min(u,v)*n+Math.max(u,v))?1<<i:0),0));
  let m=0;for(const r of A)m+=pop(r);
  const deg=Math.max(1,...Array.from({length:n},(_,v)=>[...E].filter(e=>Math.floor(e/n)===v||e%n===v).length));
  const r=rank(A);let G=A.slice(),k=0;
  while(G.some(x=>x)){
   const i=G.findIndex(x=>x),j=31-Math.clz32(G[i]),D=A[i];
   G=G.map((v,i)=>(A[i]>>j)&1?0:v&~D);
   ++k;
  }
  ck(r>=k&&k*2*deg*deg>=m&&m>0,"cut rank from induced matching");++roundCuts;
 }
}
console.log(JSON.stringify({graphs,phaseCells,slices,grams,atoms,projectionCells,roundCuts}));
