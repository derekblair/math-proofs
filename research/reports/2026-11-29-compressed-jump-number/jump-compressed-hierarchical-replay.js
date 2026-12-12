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
const pop=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
function chooseBig(a,b){if(BigInt(b)>a)return 0n;let z=1n;for(let i=0;i<b;i++)z=z*(a-BigInt(i))/BigInt(i+1);return z;}
const blank=k=>Array(k+1).fill(0n);
let fastJoins=0;
function convolution(A,B,d,k){
 let N=1<<d;
 function lift(X){
   let U=Array.from({length:d+1},()=>Array.from({length:N},()=>blank(k)));
   for(const [m,z] of X)U[pop(m)][m]=z.slice();
   for(let u=0;u<d;u++)for(let m=0;m<N;m++)if(m>>u&1){
    let s=m^(1<<u);for(let a=0;a<=d;a++)for(let p=0;p<=k;p++)U[a][m][p]+=U[a][s][p];
   }
   return U;
 }
 let L=lift(A),R=lift(B),C=Array.from({length:d+1},()=>Array.from({length:N},()=>blank(k)));
 for(let r=0;r<=d;r++)for(let m=0;m<N;m++)for(let a=0;a<=r;a++)for(let p=0;p<=k;p++)if(L[a][m][p])
   for(let q=0;p+q<=k;q++)C[r][m][p+q]+=L[a][m][p]*R[r-a][m][q];
 for(let v=0;v<d;v++)for(let m=0;m<N;m++)if(m>>v&1){
   let s=m^(1<<v);for(let a=0;a<=d;a++)for(let p=0;p<=k;p++)C[a][m][p]-=C[a][s][p];
 }
 fastJoins++;
 let O=new Map;for(let m=0;m<N;m++)if(C[pop(m)][m].some(v=>v!==0n))O.set(m,C[pop(m)][m]);return O;
}
function makeT(q,E,join){
 const B=Array.from({length:q},(_,i)=>i);
 const start=()=>B.reduce((a,_,i)=>({k:'iv',B:B.slice(0,i+1),a}),{k:'leaf',B:[]});
 const br=p=>E.reduce((a,_,e)=>!join||e%2===p?{k:'e',B,a,e}:a,start());
 let T=join?{k:'j',B,a:br(0),b:br(1)}:br(0);
 for(let i=q-1;i>=0;i--)T={k:'fv',B:B.slice(0,i),a:T};
 return T;
}
function tables(T,E,D,u,k){
 function solve(x){
  const B=x.B, S=new Map;
  function put(m,Z,U,weight=1n,shift=0){
   if(shift>k||!weight||!U.slice(0,k+1-shift).some(z=>z!==0n))return;
   const key=String(m);
   if(!S.has(key))S.set(key,{m,v:new Map});
   const V=S.get(key).v;
   if(!V.has(Z))V.set(Z,blank(k));let P=V.get(Z);
   for(let r=0;r+shift<=k;r++)P[r+shift]+=U[r]*weight;
  }
  if(x.k==='leaf'){let a=blank(k);a[0]=1n;put([],0,a);return S;}
  const A=solve(x.a);
  if(x.k==='j'){
   const Y=solve(x.b);
   for(const [s,a] of A)if(Y.has(s)){
     for(const [z,P] of convolution(a.v,Y.get(s).v,2*B.length,k))put(a.m,z,P);
   }
   return S;
  }
  for(const a of A.values())for(const [z,P] of a.v){
   if(x.k==='iv'){
     let v=B.at(-1);for(let m=1;m<1<<u;m++)if(D[v][pop(m)]??0n)put([...a.m,m],z,P);
   }else if(x.k==='fv'){
     let i=B.length,v=x.a.B[i],m=a.m[i],out=z>>(2*i+1)&1;
     put(a.m.slice(0,-1),z&((1<<(2*i))-1),P,D[v][pop(m)]??0n,pop(m)-out);
   }else if(x.k==='e'){
     const [v,w]=E[x.e],p=31-Math.clz32(a.m[v]),r=31-Math.clz32(a.m[w]&-a.m[w]),slot=(1<<(2*v+1))|(1<<(2*w));
     if(p<r)put(a.m,z,P);
     if(p===r&&!(z&slot))put(a.m,z|slot,P);
   }
  }
  return S;
 }
 return solve(T).get('')?.v.get(0)?.[k]??0n;
}
function modules(Q,D,K,join){
 const E=covers(Q), T=makeT(Q.length,E,join), out=[0n];
 for(let k=1;k<=K;k++){
  let a=0n;
  for(let u=0;u<=k;u++)a+=((k-u)%2?-1n:1n)*choose(k,u)*tables(T,E,D,u,k);
  out[k]=a;
 }
 return out;
}
function explicit(Q,parts){
 const N=parts.reduce((a,b)=>a+b.length,0);let P=Array(N).fill(0),offs=[],s=0;
 for(let i=0;i<parts.length;i++){offs.push(s);s+=parts[i].length;}
 for(let i=0;i<parts.length;i++)for(let j=0;j<parts[i].length;j++){
   const idx=offs[i]+j;P[idx]=parts[i][j]<<offs[i];
   for(let v=0;v<parts.length;v++)if(Q[i]>>v&1)P[idx]|=((1<<parts[v].length)-1)<<offs[v];
 }
 return P;
}
let seed=552697;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m;}
let tested=0,joined=0;
const K=3;
function random(d,join){
 if(!d||rng(4)===0){
   let n=1+rng(3), P=Array.from({length:n},(_,i)=>(1<<i)-1);
   return {P,D:[0n,...Array.from({length:K},(_,i)=>chooseBig(BigInt(n-1),i))]};
 }
 let q=2+rng(2), P=Array(q).fill(0);
 for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)if(!rng(3))P[j]|=1<<i;
 let Q=close(P),children=Array.from({length:q},()=>random(d-1,join)),G=explicit(Q,children.map(x=>x.P)),D=modules(Q,children.map(x=>x.D),K,join);
 const H=histogram(G), N=G.length;
 for(let k=1;k<=K;k++){
  let W=0n;
  for(let b=0;b<N;b++){let j=N-1-b;if(j<k)W+=H[b]*chooseBig(BigInt(b),k-1-j);}
  if(D[k]!==W)throw Error(JSON.stringify({Q,d,N,H:H.map(String),D:D.map(String),W:String(W),k,join}));
 }
 tested++;joined+=+join;return {P:G,D};
}
for(let t=0;t<135;t++)random(t<106?1:2,t%4===0);
const M=10n**100n, A=[0n,1n,M-1n,(M-1n)*(M-2n)/2n], B=[0n,1n,M,(M)*(M-1n)/2n];
const D=modules([0,1],[A,B],K,true);
for(let k=1;k<=K;k++)if(D[k]!==chooseBig(2n*M,k-1))throw Error("large chained modules");
let chain=[0n,1n,0n,0n], L=1n;
let bad=modules([0,0],[[0n,1n,0n,0n],[0n,1n,0n,0n]],K,true);
for(let depth=1;depth<=120;depth++){
 L*=2n;chain=modules([0,1],[chain,chain],K,depth%3===0);
 for(let k=1;k<=K;k++)if(chain[k]!==chooseBig(L-1n,k-1))throw Error("reused chain DAG");
 bad=modules([0,1],[bad,bad],K,depth%3===0);
 if(depth>=2&&bad.slice(1).some(x=>x!==0n))throw Error("reused nonchain DAG");
}
console.log(JSON.stringify({tested,joined,fastJoins,huge:true,reuseDepth:120,dagLabels:String(L)}));
