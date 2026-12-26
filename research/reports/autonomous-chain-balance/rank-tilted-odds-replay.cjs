'use strict';
const assert=require('node:assert/strict');let seed=0x143285de;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
function pop(x){let b=0;for(;x;x&=x-1)b++;return b;}
const fac=[1n];for(let i=1;i<=30;i++)fac.push(fac.at(-1)*BigInt(i));
function bin(n,k){return fac[n]/fac[k]/fac[n-k];}
function dp(n,pre){
 const F=(1<<n)-1,A=new Float64Array(F+1),B=new Float64Array(F+1);A[0]=1;B[F]=1;
 for(let s=0;s<=F;s++)if(A[s])for(let x=0;x<n;x++)if(!(s>>x&1)&&!(pre[x]&~s))A[s|1<<x]+=A[s];
 for(let s=F-1;s>=0;s--)if(A[s])for(let x=0;x<n;x++)if(!(s>>x&1)&&!(pre[x]&~s))B[s]+=B[s|1<<x];
 return [A,B];
}
let count=0,positive=0,minor=0,derivatives=0,groups3=0,fixedRank=0,exact=0,groups4=0,rankMixture=0;
function audit(n,pre){
 const F=(1<<n)-1,[A,B]=dp(n,pre),N=n-1;
 for(let trial=0;trial<15;trial++){
  const a=rng(n), d=pop(pre[a]), succ=pre.reduce((v,m)=>v+Number(Boolean(m>>a&1)),0);
  const Q=Array.from({length:n},(_,i)=>i).filter(i=>i!==a&&!(pre[a]>>i&1)&&!(pre[i]>>a&1));
  if(Q.length<2)continue;
  for(let i=Q.length-1;i>0;i--){const j=rng(i+1);[Q[i],Q[j]]=[Q[j],Q[i]];}
  const m=2+rng(Math.min(4,Q.length)-1);
  let groups=Array(m).fill(0);for(let i=0;i<m;i++)groups[i]=1<<Q[i];
  for(let i=m;i<Q.length;i++)if(rng(100)<55)groups[rng(m)]|=1<<Q[i];
  const sz=groups.map(pop), dim=1<<m;
  const cells=Array(dim).fill(0n), degree=Array.from({length:dim},()=>Array(N+1).fill(0n));
  const feasible=[];
  for(let s=0;s<=F;s++)if(A[s]&&!(s>>a&1)&&B[s|1<<a]){
   const w=BigInt(A[s])*BigInt(B[s|1<<a]), k=pop(s);
   let c=0,ok=true;
   for(let i=0;i<m;i++){const t=s&groups[i];if(t===groups[i])c|=1<<i;else if(t){ok=false;break;}}
   if(!ok)continue;
   cells[c]+=w;degree[c][k]+=w*bin(N,k);
  }
  if(!cells[0]||!sz.every((_,i)=>cells[1<<i]>0n))continue;
  positive++;groups3+=Number(m===3);groups4+=Number(m===4);if(d===0||succ===0)minor++;
  const product=sz.reduce((v,_,i)=>v*cells[1<<i],1n);
  const szsum=sz.reduce((a,b)=>a+b,0);
  const ratio=(d0)=>[sz.reduce((p,u)=>p*BigInt(d0+u+1),1n),BigInt(d0+1)**BigInt(m-1)*BigInt(d0+szsum+1)];
  const [num,den]=ratio(d);
  const L=cells[dim-1]*cells[0]**BigInt(m-1);
  assert(L*den>=product*num);count++;
  // Dual result conditions all groups before instead of after, not same star inequality for m>2; for m=2 it is symmetric.
  if(m===2){const [a0,b0]=ratio(succ);assert(L*b0>=product*a0);count++;}
  for(const [p,q] of [[1n,5n],[1n,1n],[7n,2n]]){
   const W=degree.map(row=>row.reduce((v,w,k)=>v+w*p**BigInt(k)*q**BigInt(N-k),0n));
   const K=degree.map(row=>row.reduce((v,w,k)=>v+BigInt(k)*w*p**BigInt(k)*q**BigInt(N-k),0n));
   const b0=W[0];assert(b0>0n);
   let wp=1n;
   for(let i=0;i<m;i++){const i0=1<<i;wp*=W[i0];assert(K[i0]*b0 >= W[i0]*K[0]+BigInt(sz[i])*W[i0]*b0);derivatives++;}
   assert(W[dim-1]*b0**BigInt(m-1)>=wp);exact++;
  }
  // Exact data-dependent beta-prime ratio for the entire base rank mixture.
  function mixMoment(h){
   let out=0n;
   for(let k=0;k<=N;k++)if(degree[0][k]){
    assert(N-k>=h);let num=1n,den=1n;
    for(let j=0;j<h;j++){num*=BigInt(k+1+j);den*=BigInt(N-k-j);}
    assert(fac[N]%den===0n);
    out+=(degree[0][k]/bin(N,k))*num*(fac[N]/den);
   }
   return out;
  }
  const rateNum=mixMoment(szsum)*(fac[N]*cells[0])**BigInt(m-1),rateDen=sz.reduce((v,u)=>v*mixMoment(u),1n);
  assert(L*rateDen>=product*rateNum);rankMixture++;
  // Fixed-rank base (its before-ideal size forced) gives beta-prime moments.
  const rank=degree[0].findIndex(x=>x>0n);
  if(degree[0].every((x,k)=>x===0n||k===rank)&&N-rank>=szsum){
   const u=szsum, b=N-rank+1, a0=rank+1;
   function zmom(s){let x=1n,y=1n;for(let i=0;i<s;i++){x*=BigInt(a0+i);y*=BigInt(b-1-i);}return [x,y];}
   let [nn,dd]=zmom(u);
   for(const l of sz){let [x,y]=zmom(l);nn*=y;dd*=x;}
   assert(L*dd>=product*nn);fixedRank++;
  }
 }
}
for(let z=0;z<2200;z++){
 const n=5+rng(9), pre=Array(n).fill(0), dens=3+rng(52);
 for(let x=0;x<n;x++)for(let y=0;y<x;y++)if(rng(100)<dens)pre[x]|=1<<y|pre[y];
 audit(n,pre);
}
function rise(j,s){let p=1n;for(let i=1;i<=s;i++)p*=BigInt(j+i);return p;}
function sharp(d,sz,m,k){
  const r=sz.length, A=Array(1<<r).fill(0n);
  for(let S=0;S<A.length;S++){
    const left=sz.reduce((p,u,i)=>p+(S>>i&1?u:0),0),right=sz.reduce((p,u)=>p+u,0)-left;
    let b=fac[d];for(const u of sz)b*=fac[u];
    for(let j=0;j<k;j++){const v=rise(j,d+left)*rise(m-j,right);assert(v%b===0n);A[S]+=v/b;}
    // Direct division is exact: two independent multinomial counts.
  }
  const L=A.at(-1)*A[0]**BigInt(r-1),R=sz.reduce((p,_,i)=>p*A[1<<i],1n);
  const num=sz.reduce((p,u)=>p*BigInt(d+u+1),1n),den=BigInt(d+1)**BigInt(r-1)*BigInt(d+sz.reduce((a,b)=>a+b,0)+1);
  assert(L*den>=R*num);
  return [d,sz,m,k,Number(L)/Number(R),Number(num)/Number(den)];
}
const sharpCases=[];
for(let d=0;d<=3;d++)for(const g of [[1,1],[2,3],[1,1,1],[1,2,3]])for(const m of [100,10000,1000000])sharpCases.push(sharp(d,g,m,Math.floor(Math.sqrt(m))));
console.log(JSON.stringify({count,positive,minor,derivatives,groups3,groups4,fixedRank,exact,rankMixture,sharpCases:sharpCases.filter(x=>x[2]===1000000)}));