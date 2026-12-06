// Exact arithmetic checks underpinning the explicit quantitative variance-range extraction.
const assert=(p,m)=>{if(!p)throw Error(m)};
let stats={posets:0,atoms:0,meanTriples:0,rectangleMeans:0,logConcavity:0,varianceBounds:0,ratioBounds:0,constants:0};
function check(m,n,L){
 const paths=[],g=Array(m+1).fill(0);function dfs(i,j){if(i===m&&j===n){paths.push(g.slice());return;}if(i<m){g[i+1]=j;dfs(i+1,j);}if(j<n&&i>=L[j])dfs(i,j+1);}dfs(0,0);
 const N=BigInt(paths.length);stats.posets++;assert(N>0n,'paths');
 for(let i=1;i<=m;i++){
  const c=Array(n+1).fill(0n);for(const p of paths)c[p[i]]++;let pmax=c.reduce((a,b)=>a>b?a:b,0n),j0=c.indexOf(pmax);
  for(let j=0;j<=n;j++){assert(c[j]*BigInt(i+j)<=N*BigInt(i),'atom bound');stats.atoms++;if(j>0&&j<n){assert(c[j]*c[j]>=c[j-1]*c[j+1],'log concavity');stats.logConcavity++;}}
  let V=paths.reduce((s,p)=>s+BigInt((p[i]-j0)**2),0n);assert(V*pmax*pmax<=648n*N*N*N,'second moment');stats.varianceBounds++;
  const mean=paths.reduce((s,p)=>s+BigInt(p[i]),0n),varnum=paths.reduce((s,p)=>s+(BigInt(p[i])*N-mean)**2n,0n);
  // If mode at most 1/8, exact general low-atom variance lower bound.
  if(8n*pmax<=N)assert(128n*varnum*pmax*pmax>=N**5n,'low-atom lower');
 }
 for(let l=0;l<m;l++)for(let i=l+1;i<m;i++)for(let k=i+1;k<=m;k++){
  const cells=new Map;for(const G of paths){const key=G[l]*(n+1)+G[k],v=cells.get(key)||[0n,0n];v[0]++;v[1]+=BigInt(G[k]-G[i]);cells.set(key,v);}
  for(let [z,[den,y]]of cells){const a=Math.floor(z/(n+1)),b=z%(n+1);assert(y*BigInt(k-l)>=den*BigInt((b-a)*(k-i)),'conditional mean upper barrier');stats.meanTriples++;}
 }
 for(let N0=1;N0<=n;N0++){// suffix X starting strictly after every predecessor of y_1..y_N0
  let first=L[N0-1]+1;if(first>m)continue;
  for(let a=first;a<m;a++)for(let b=a+1;b<=m;b++){
   const cells=new Map;for(const G of paths){let j=G[a];if(j>=N0)continue;const v=cells.get(j)||[0n,0n];v[0]++;v[1]+=BigInt(G[b]-j);cells.set(j,v);}
   for(let [j,[den,y]]of cells){assert(y*BigInt(m-a+1)>=den*BigInt((b-a)*(N0-1-j)),'rectangle mean');stats.rectangleMeans++;}
  }
 }
}
for(let m=1;m<=5;m++)for(let n=1;n<=5;n++){const L=Array(n).fill(0);function go(j,a){if(j===n){check(m,n,L);return;}for(let b=a;b<=m;b++){L[j]=b;go(j+1,b);}}go(0,0);}
const ceilLog=x=>{let l=0n,p=1n;while(p<x){p*=2n;l++;}return l;};
function constants(k){
 const B=8n*k,K=16n*(B+1n)**2n,L=ceilLog(64n*k),D=3n*k*(L+1n),C=10000000n*K*D,T=100n*K*D,L2=ceilLog(300000n*k),t=2n+100n*K*L2,H=C*t,Kb=16000n*k*H+1n;
 assert(D>=26n*k&&D>=1n&&C>=200000n*D&&T/D===100n*K,'scale');
 assert(K>=16n*(B+1n)**2n&&Kb>=16n*D&&Kb>=20n,'size');
 // 1+eta slope distortion times the missing far-side X position; verify
 // ((1+eta)^2/(1-eta))*(1+2/C) < 1+1/K.
 const J=100n*K;assert((J+1n)**2n*(C+2n)*K<(K+1n)*J*(J-1n)*C,'slope margin');
 assert(T-D>K&&T-D>0n,'both Y lengths');
 assert(Kb<10n**21n*k**6n*L*L2,'coarse K bound');
 assert(2n**L>=64n*k&&2n**L2>=300000n*k,'log bounds');
 stats.constants++;return {B,K,D,C,T,L2,Kb};
}
let seed=23873;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return BigInt(seed>>>8)%n};
for(let k of [8n,9n,12n,64n,100n,1000n,10n**6n,10n**12n]){
 const {B,K}=constants(k);
 for(let rep=0;rep<100;rep++){
  const j=K+1n+rnd(K*3n),r=K+1n+rnd(K*3n),i=1n+rnd(100000n); // n-j=r
  // minimal positive m-i satisfying strict slope hypothesis
  const u=i*r*K/(j*(K+1n))+1n;
  assert(r*i*K<u*j*(K+1n),'hypothesis');
  for(let d of [0n,1n,B/2n,B-1n]){
   const ell=j-d;
   // ratio = (1+u/(r+d+1))/(1+(i-1)/ell)
   const a=(r+d+1n+u)*ell,b=(r+d+1n)*(ell+i-1n);
   assert(a*8n*(B+1n)>=b*(8n*(B+1n)-1n),'ratio lower bound');stats.ratioBounds++;
  }
 }
}
console.log(JSON.stringify(stats));