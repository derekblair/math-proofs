'use strict';
// Exact small-matrix replay of heavy/light decomposition and sparse bucket recovery.
const ok=(x,s)=>{if(!x)throw Error(s);};
let state=278209571;
function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0;}
const R=(n)=>rand()%n;let cases=0,entries=0,heavyBlocks=0,lightWrites=0,peak=0,rows=0,rejectedSketches=0;
const mat=(n,m)=>Array.from({length:n},()=>Array(m).fill(0));
function trial(n,regime){
 const C=[];
 for(let q=0;q<4;++q){
  const t=1+R(5), a=Array.from({length:n},()=>R(t)),b=Array.from({length:n},()=>R(t));
  C.push([a,b]);if(regime<2)C.push([a.slice(),b.slice()]);
 }
 for(let k=0;k<n*(regime===0?1:3);++k){
  const a=Array(n).fill(1),b=Array(n).fill(2);a[R(n)]=b[R(n)]=0;C.push([a,b]);
 }
 if(regime===0){const a=Array(n).fill(1),b=Array(n).fill(2);for(let i=0;i<Math.floor(n/4);++i)a[i]=b[i]=0;C.push([a,b]);}
 const T=mat(n,n),allHeavy=[],light=Array.from({length:n},()=>[]);
 const delta=2+R(4);
 for(const [a,b] of C){
  const groups=new Map();
  for(let i=0;i<n;++i){
   if(!groups.has(a[i]))groups.set(a[i],[[],[]]);groups.get(a[i])[0].push(i);
   if(!groups.has(b[i]))groups.set(b[i],[[],[]]);groups.get(b[i])[1].push(i);
  }
  for(const [X,Y] of groups.values())if(X.length&&Y.length){
   for(const i of X)for(const j of Y)T[i][j]^=1;
   if(Math.min(X.length,Y.length)>delta)allHeavy.push([X,Y]);
   else for(const i of X)for(const j of Y){light[i].push(j);++lightWrites;}
  }
 }
 heavyBlocks+=allHeavy.length;peak=Math.max(peak,allHeavy.length);
 const N=T.map(row=>row.reduce((a,b)=>a+b,0));
 // Estimate every row support using only random Bernoulli parity measurements.
 const exps=Array.from({length:Math.ceil(Math.log2(n))+2},(_,i)=>i+1), est=[];
 for(const e of exps){
  const mask=(1<<e)-1,wins=Array(n).fill(0),trials=640;
  for(let t=0;t<trials;++t){
   const inc=Array.from({length:n},()=>Number((rand()&mask)===0)), F=Array(n).fill(0);
   for(const [X,Y] of allHeavy){
    let x=0;for(const j of Y)x^=inc[j];
    if(x)for(const i of X)F[i]^=1;
   }
   for(let i=0;i<n;++i){
    for(const j of light[i])F[i]^=inc[j];wins[i]+=F[i];
   }
  }
  est.push(wins.map(w=>w>=trials/4));
 }
 const G=new Map(),out=Array.from({length:n},()=>new Set());
 for(let i=0;i<n;++i){
  let j=est.findLastIndex(a=>a[i]);
  if(j<0){ok(N[i]===0,'wrong zero-row estimate');continue;}
  const d=2**(j+1);
  ok(N[i]>0&&N[i]/4<=d&&d<=8*N[i],'constant-factor row estimate');
  const q=Math.min(8*d,8*n);if(!G.has(q))G.set(q,[]);G.get(q).push(i);++rows;
 }
 for(const [b,group] of G)for(let t=0;t<48;++t){
  const h=Array.from({length:n},()=>R(b)),w=Array.from({length:n},()=>rand()&65535), A=mat(n,b);
  // Pack GF(2) parity, column-bit tests and independent fingerprint into one XOR value.
  const wt=Array.from({length:n},(_,j)=>((w[j]<<8)|(j<<1)|1)>>>0);
  for(const [X,Y] of allHeavy){
   const col=Array(b).fill(0);for(const j of Y)col[h[j]]^=wt[j];
   for(const i of X)if(group.includes(i))for(let k=0;k<b;++k)A[i][k]^=col[k];
  }
  for(const i of group){
   for(const j of light[i])A[i][h[j]]^=wt[j];
   for(let k=0;k<b;++k){const a=A[i][k]>>>0;if(!(a&1))continue;
    const j=(a>>>1)&127;
    if(j<n&&h[j]===k&&a===wt[j])out[i].add(j);
    else ++rejectedSketches;
   }
  }
 }
 for(let i=0;i<n;++i)for(let j=0;j<n;++j){ok(out[i].has(j)===!!T[i][j],'recover exact sparse support');entries+=T[i][j];}
 ++cases;
}
for(let i=0;i<18;++i)trial(21+R(42),i%3);
ok(rejectedSketches>0,'exercise false singleton validation');
console.log({cases,entries,heavyBlocks,lightWrites,peak,rows,rejectedSketches});
