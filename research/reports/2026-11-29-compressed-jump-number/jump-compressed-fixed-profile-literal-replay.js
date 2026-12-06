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
function explicit(Q,parts){
 const N=parts.reduce((a,b)=>a+b.length,0);let P=Array(N).fill(0),offs=[],s=0;
 for(let i=0;i<parts.length;i++){offs.push(s);s+=parts[i].length;}
 for(let i=0;i<parts.length;i++)for(let j=0;j<parts[i].length;j++){
   const idx=offs[i]+j;P[idx]=parts[i][j]<<offs[i];
   for(let v=0;v<parts.length;v++)if(Q[i]>>v&1)P[idx]|=((1<<parts[v].length)-1)<<offs[v];
 }
 return P;
}
const pop=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
const min=x=>31-Math.clz32(x&-x),max=x=>31-Math.clz32(x);
const K=4;
function blank(){return Array.from({length:K+1},(_,i)=>Array(i?1<<(i-1):0).fill(0n));}
function leaf(n){
 let D=blank(),a=1n;
 for(let k=1;k<=K;k++){
  if(k>n)a=0n;else if(k>1)a=a*BigInt(n-k+1)/BigInt(k-1);
  D[k][0]=a;
 }
 return D;
}
let validMasks=0;
function viaModules(Q,D){
 let B=blank(),q=Q.length,E=covers(Q),M=Array(q);
 for(let k=1;k<=K;k++) {
  function masks(i,U,C){
   if(i<q){for(let s=1;s<1<<k;s++)if(D[i][pop(s)][0]){
    M[i]=s;masks(i+1,U|s,C+pop(s));
   }return;}
   if(U!==(1<<k)-1)return;
   let I=0,O=0;
   for(const [v,w] of E){
    const p=max(M[v]),r=min(M[w]);
    if(p>r)return;
    if(p===r){
      if(O>>v&1||I>>w&1)return;O|=1<<v;I|=1<<w;C--;
    }
   }
   if(C!==k)return;
   validMasks++;
   let forbidden=0;
   for(const [v,w] of E){const p=max(M[v]),r=min(M[w]);
     if(r===p+1&&!(O>>v&1)&&!(I>>w&1))forbidden|=1<<p;
   }
   for(let T=0;T<B[k].length;T++)if(!(T&forbidden)){
     let z=1n;
     for(let v=0;v<q;v++){
      let a=Array.from({length:k},(_,i)=>i).filter(j=>M[v]>>j&1), t=0;
      for(let j=0;j+1<a.length;j++)if(a[j]+1===a[j+1]&&(T>>a[j]&1))t|=1<<j;
      z*=D[v][a.length][t];
     }
     B[k][T]+=z;
   }
  }
  masks(0,0,0);
 }
 return B;
}
let totalOrders=0;
function literal(P){
 const n=P.length,A=blank(),G=(1<<n)-1, cuts=Array.from({length:K+1},()=>[]);
 for(let m=0;m<1<<(n-1);m++)if(pop(m)<K)cuts[pop(m)+1].push(m);
 function ext(S,last,J){
  if(S===G){
   totalOrders++;
   for(let k=1;k<=K;k++)for(const M of cuts[k])if(!(J&~M)){
    let F=0,t=0;
    for(let j=0;j<n-1;j++)if(M>>j&1){if(J>>j&1)F|=1<<t;t++;}
    for(let R=F;;R=(R-1)&F){A[k][R]++;if(!R)break;}
   }
   return;
  }
  const t=pop(S)-1;
  for(let v=0;v<n;v++)if(!(S>>v&1)&&(S&P[v])===P[v]){
   let next=S|1<<v;ext(next,v,last<0||P[v]>>last&1?J:J|1<<t);
  }
 }
 ext(0,-1,0);return A;
}
let seed=85723;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m;}
let tested=0, profiles=0,maxExpanded=0;
function run(Q,C){
 const P=explicit(Q,C.map(x=>x.P)),D=viaModules(Q,C.map(x=>x.D));
 if(P.length<=10){
  let L=literal(P);
  for(let k=1;k<=K;k++)for(let t=0;t<L[k].length;t++){
   if(D[k][t]!==L[k][t])throw Error(JSON.stringify({Q,P,k,t,g:String(D[k][t]),e:String(L[k][t])}));
   profiles++;
  } tested++;maxExpanded=Math.max(maxExpanded,P.length);
 }
 return {P,D};
}
function outer(d){
 if(!d||!rng(4)){let n=1+rng(2);return {P:Array.from({length:n},(_,i)=>(1<<i)-1),D:leaf(n)};}
 let n=2+rng(3),Q=Array(n).fill(0);
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rng(3)===0)Q[v]|=1<<u;
 return run(close(Q),Array.from({length:n},()=>outer(d-1)));
}
for(let t=0;t<300;t++)outer(t<235?1:2);
const C=()=>({P:[0],D:leaf(1)});
run([0,0,3],[C(),C(),C()]);run([0,1,0],[C(),C(),C()]);
const M=10n**75n, A=blank();A[1][0]=1n;A[2][0]=M-1n;A[3][0]=(M-1n)*(M-2n)/2n;
A[4][0]=(M-1n)*(M-2n)*(M-3n)/6n;
const H=viaModules([0,0],[A,A]);
if(H[2][1]!==2n||H[3][3]!==2n*(M-1n))throw Error("large split-chain count");
console.log(JSON.stringify({tested,profiles,validMasks,totalOrders,maxExpanded,huge:true}));
