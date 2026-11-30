"use strict";
// Exact binary seven-input-bit / four-survivor capacity and at-most-four-switch separation.
const N=7,D=35,E=1740n,J=121800n;
const active=["0000000","0000011","0000111","0010100","0010101","0011100"];
const B=[
[0,0,1740,1740],[3480,-4176,4785,-696],[770,3654,-615,-696],
[1740,8352,-4350,522],[-3855,-783,1500,522],[3000,-2088,1050,522]
].map(row=>row.map(BigInt));
const Ainv=[
[3480,-1392,-1392,1044,1044,1044],[0,10962,462,-9744,-3444,756],
[0,-6090,560,12180,-945,-4620],[0,0,10500,0,-6300,-10500],
[0,0,-4200,0,14700,4200],[0,0,-2450,0,-1575,12600]
].map(row=>row.map(BigInt));
const primes=[2n,3n,5n,7n];
const reps=[0,1,2,3,5,6],sz=[2,4,4,2,2,2].map(BigInt);
const tobin=(x,n)=>x.toString(2).padStart(n,"0");
const rev=s=>[...s].reverse().join("");
const comp=s=>s.replace(/[01]/g,x=>x==="0"?"1":"0");
const orbit=s=>[...new Set([s,rev(s),comp(s),comp(rev(s))])].sort();
const groups=Array.from({length:16},(_,i)=>reps.indexOf(parseInt(orbit(tobin(i,4))[0],2)));
const sum=a=>a.reduce((x,y)=>x+y,0n);
function direct(s){
 const row=Array(16).fill(0n);
 for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)for(let c=b+1;c<N;c++)for(let d=c+1;d<N;d++)
  row[parseInt(s[a]+s[b]+s[c]+s[d],2)]++;
 return row;
}
// Independent prefix subsequence DP, using all string labels rather than index quadruples.
function dp(s){
 const counts=[new Map([["",1n]]),new Map(),new Map(),new Map(),new Map()];
 for(const bit of s)for(let k=4;k>=1;k--)for(const [p,v] of counts[k-1]){
  const q=p+bit;
  counts[k].set(q,(counts[k].get(q)||0n)+v);
 }
 return Array.from({length:16},(_,i)=>counts[4].get(tobin(i,4))||0n);
}
function aggregate(row){
 const a=Array(6).fill(0n);
 row.forEach((x,i)=>a[groups[i]]+=x);
 return a;
}
function powerRat(bases,exponents){
 let p=1n,q=1n;
 for(let i=0;i<bases.length;i++){
  const e=exponents[i]; if(e>0n)p*=bases[i]**e; if(e<0n)q*=bases[i]**(-e);
 }
 return [p,q];
}
function factors(c,h){
 let x=c;
 for(let j=0;j<primes.length;j++)while(x%primes[j]===0n){
  x/=primes[j]; h[j]+=c;
 }
 if(x!==1n)throw Error("unexpected prime in active row");
}
const A=active.map(s=>aggregate(direct(s)));
for(let i=0;i<6;i++){
 const h=[0n,0n,0n,0n];
 for(const c of direct(active[i]))if(c>0n)factors(c,h);
 for(let k=0;k<4;k++)if(sum(A[i].map((x,j)=>x*B[j][k]))!==E*h[k])throw Error("active equations");
 for(let j=0;j<6;j++)if(sum(Ainv[i].map((x,k)=>x*A[j][k]))!==(i===j?J:0n))
  throw Error("integer inverse");
}
const scale=10n**12n;
const lo=[1000000000000n,314072008289n,101393952996n,357477222669n,26938909173n,119598391803n];
const hi=lo.map((x,i)=>x+(i===0?0n:1n));
const wsum=sz.map((x,i)=>x*lo[i]); const Zlo=sum(wsum), Zhi=sum(sz.map((x,i)=>x*hi[i]));
for(let i=0;i<6;i++){
 const [p,q]=powerRat(primes,B[i]);
 const x=p*scale**E,u=q*BigInt(D)**E;
 if(lo[i]**E*u>x||hi[i]**E*u<x)throw Error("unnormalized weight enclosure");
 const b=Ainv[i].map((x,j)=>x*sz[j]*(x<0n?hi[j]:lo[j]));
 if(sum(b)<=0n)throw Error("nonpositive primal coefficient");
 if(i===4){
  const up=sum(Ainv[i].map((x,j)=>x*sz[j]*(x<0n?lo[j]:hi[j])));
  // Exact interval placing the compulsory orbit mass between 5735 and 5736 parts per million.
  if(35n * sum(b)*1000000n <= 5735n*J*Zhi || 35n*up*1000000n >= 5736n*J*Zlo)
   throw Error("compulsory mass enclosure");
 }
}
const switches=s=>[...s].slice(1).reduce((v,c,i)=>v+ +(c!==s[i]),0);
if(switches(active[4])!==5)throw Error("required word");
const Q4=[428292820n,269029570n,88363640n,153104930n,10861840n,50347200n];
const Qden=10n**9n;
if(sum(Q4)!==Qden)throw Error("Q restricted normalization");
let fullWords=0,orb=0,strict=0,restricted=0;
const countProduct=row=>row.reduce((a,c)=>c>0n?a*c**c:a,1n);
for(let a=0;a<(1<<N);a++){
 const s=tobin(a,N),row=direct(s);
 if(String(row)!==String(dp(s))||sum(row)!==BigInt(D))throw Error("row count mismatch");
 fullWords++;
 if(s!==orbit(s)[0])continue;
 ++orb;
 const r=aggregate(row),num=countProduct(row);
 let [p,q]=powerRat(primes,primes.map((_,k)=>sum(B.map((v,j)=>v[k]*r[j]))));
 const aL=num**E*q;
 if(active.includes(s)?aL!==p:aL>=p)throw Error("all-word KL comparison failed");
 if(!active.includes(s))++strict;
 if(switches(s)<=4){
  ++restricted;
  // D(P||Q_restricted) <= ln[Zlo/scale/(1+1/50000)].
  p=num*Qden**BigInt(D);q=BigInt(D)**BigInt(D);
  for(let j=0;j<6;j++){p*=sz[j]**r[j];q*=Q4[j]**r[j];}
  if(p*(scale*50001n)**BigInt(D)>q*(50000n*Zlo)**BigInt(D))
   throw Error("quantified restricted KL upper failed");
 }
}
if(fullWords!==128||orb!==36||strict!==30||restricted!==32)throw Error("coverage");
console.log(JSON.stringify({fullWords,orb,strict,restricted,active,A:A.map(r=>r.map(String)),Zlo:String(Zlo),Zhi:String(Zhi),
 gapFactor:"50001/50000"}));
