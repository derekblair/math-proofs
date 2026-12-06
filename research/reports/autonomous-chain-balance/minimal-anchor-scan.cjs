'use strict';
let seed=0x51ecb541;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
const pop=x=>{let a=0;for(;x;x&=x-1)a++;return a;};
function audit(n,pre){
 // pre bit masks are transitive by generation; ideal DP prefix / suffix
 const N=1<<n,F=N-1,A=new Float64Array(N),B=new Float64Array(N);A[0]=1;B[F]=1;
 for(let s=0;s<N;s++)if(A[s])for(let x=0;x<n;x++)if(!(s>>x&1)&&!(pre[x]&~s))A[s|1<<x]+=A[s];
 for(let s=F-1;s>=0;s--)if(A[s])for(let x=0;x<n;x++)if(!(s>>x&1)&&!(pre[x]&~s))B[s]+=B[s|1<<x];
 const pairs=[];
 for(let a=0;a<n;a++)if(!pre[a]){
  const Q=[];
  for(let x=0;x<n;x++)if(x!==a&&!(pre[x]>>a&1))Q.push(x);
  const ps=[];
  for(let i=0;i<Q.length;i++)for(let j=i+1;j<Q.length;j++){let x=Q[i],y=Q[j];if(!(pre[x]>>y&1)&&!(pre[y]>>x&1))ps.push({x,y,c:[0,0,0,0]});}
  for(let s=0;s<N;s++)if(A[s]&&!(s>>a&1)&&B[s|1<<a]){
   const w=A[s]*B[s|1<<a];for(const {x,y,c} of ps)c[((s>>x)&1)*2+((s>>y)&1)]+=w;
  }
  for(const {x,y,c} of ps)if(c[1]*c[2])pairs.push({a,x,y,c,value:c[0]*c[3]/(c[1]*c[2])});
 }
 return pairs;
}
let best=100, bestD=null, pairs=0, count=0;
for(let z=0;z<14000;z++){
 const n=5+rng(10), pre=Array(n).fill(0), dens=4+rng(67);
 for(let x=0;x<n;x++)for(let y=0;y<x;y++)if(rng(100)<dens)pre[x]|=1<<y|pre[y];
 const found=audit(n,pre);pairs+=found.length;for(const p of found){if(p.value<best){best=p.value;bestD={n,pre,...p};}if(3n*BigInt(p.c[0])*BigInt(p.c[3])<4n*BigInt(p.c[1])*BigInt(p.c[2]))count++;}
}
console.log(JSON.stringify({best,bestD,pairs,count}));