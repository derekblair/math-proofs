"use strict";
function close(pre){
 let P=pre.slice();
 for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)if(P[j]>>i&1)P[j]|=P[i];
 return P;
}
function covers(P){
 const E=[];
 for(let u=0;u<P.length;u++)for(let v=0;v<P.length;v++)if(P[v]>>u&1&&!P.some((_,w)=>P[v]>>w&1&&P[w]>>u&1))E.push([u,v]);
 return E;
}
function histogram(P){
 let n=P.length,N=1<<n;
 if(!n)return [1n];
 let D=Array.from({length:N},()=>Array(n).fill(null));
 for(let S=0;S<N-1;S++)for(let b=0;b<n;b++)if(!(S>>b&1)&&(S&P[b])===P[b]){
  let z=D[S|1<<b][b];
  if(!z)z=D[S|1<<b][b]=Array(n).fill(0n);
  if(!S)z[0]++;
  for(let a=0;a<n;a++)if(D[S][a]){let d=P[b]>>a&1;for(let c=0;c+d<n;c++)z[c+d]+=D[S][a][c];}
 }
 return D[N-1].reduce((A,b)=>b?A.map((v,i)=>v+b[i]):A,Array(n).fill(0n));
}
function topo(P){
 let n=P.length,N=1<<n,D=Array(N).fill(0n);D[0]=1n;
 for(let S=0;S<N-1;S++)if(D[S])for(let b=0;b<n;b++)if(!(S>>b&1)&&(S&P[b])===P[b])D[S|1<<b]+=D[S];
 return D[N-1];
}
function moment(P,E){
 let n=P.length, Z=Array(n).fill(0n);
 for(let M=0;M<1<<E.length;M++){
  let par=Array.from({length:n},(_,i)=>i),g=0,ins=0,outs=0,ok=true;
  for(let i=0;i<E.length;i++)if(M>>i&1){
   const [u,v]=E[i];if(outs>>u&1||ins>>v&1){ok=false;break;}
   outs|=1<<u;ins|=1<<v;g++;
   let p=par[u],q=par[v];for(let j=0;j<n;j++)if(par[j]===p)par[j]=q;
  }
  if(!ok)continue;
  let ks=[...new Set(par)],C=par.map(z=>ks.indexOf(z)),Q=Array(ks.length).fill(0);
  for(let i=0;i<E.length;i++)if(!(M>>i&1)){let [u,v]=E[i];Q[C[v]]|=1<<C[u];}
  Z[g]+=topo(Q);
 }
 return Z;
}
const choose=(a,b)=>{let x=1n;for(let i=1;i<=b;i++)x=x*BigInt(a+1-i)/BigInt(i);return x;};
const pc=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
function maskCount(P,L,K){
 const q=P.length,E=covers(P),D=Array(q);
 let count=0n,accepted=0;
 function go(i,u,c,m){
  if(i===q){
   if(u!==((1<<K)-1))return;
   let I=Array(q).fill(0),O=I.slice();
   for(const [a,b] of E){
    let p=31-Math.clz32(D[a]),z=31-Math.clz32(D[b]&-D[b]);if(p>z)return;
    if(p===z){let bit=1<<p;if((O[a]&bit)||(I[b]&bit))return;O[a]|=bit;I[b]|=bit;c--;}
   }
   if(c!==K)return;
   accepted++;count+=m;return;
  }
  for(let x=1;x<(1<<K);x++){
    const a=pc(x);if(BigInt(a)>L[i])continue;
    let z=1n;
    for(let j=1;j<a;j++)z=z*(L[i]-BigInt(j))/BigInt(j);
    D[i]=x;go(i+1,u|x,c+a,m*z);
  }
 }
 go(0,0,0,1n);return [count,accepted];
}
let seed=163733;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m;}
let tests=0,accepted=0;
for(let t=0;t<450;t++){
 const n=1+rng(5),P=Array(n).fill(0),L=Array.from({length:n},()=>BigInt(1+rng(3)));
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rng(3)===0)P[v]|=1<<u;
 const Q=close(P),H=histogram(Q),K=n-H.findLastIndex(v=>v>0n);
 const T=L.flatMap((z,i)=>Array(Number(z)).fill(i)),N=T.length;
 const G=T.map((v,i)=>T.reduce((x,u,j)=>x|((u===v&&j<i||Q[v]>>u&1)?1<<j:0),0));
 const ext=histogram(G),peak=ext.findLastIndex(v=>v>0n);
 const [ans,a]=maskCount(Q,L,K);
 if(N-peak!==K||ext[peak]!==ans)throw Error(JSON.stringify({Q,L:L.map(String),K,ans:String(ans),expected:String(ext[peak])}));
 tests++;accepted+=a;
}
const p=10n**90n;
const [c]=maskCount([0,0],[p,p+1n],2);if(c!==2n)throw Error("huge disjoint chains");
console.log(JSON.stringify({tests,accepted,huge:1}));
