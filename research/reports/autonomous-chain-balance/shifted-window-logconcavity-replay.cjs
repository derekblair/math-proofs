"use strict";
let seed=0x013f68a;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function count(p,r,d,L){let n=p.length,ans=0;function f(mask,k){if(k===L+n){ans++;return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)&&r[j]<=k&&k<=d[j])f(mask|1<<j,k+1)}f(0,L);return ans}
function closure(p,r,d){r=r.slice();d=d.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)r[j]=Math.max(r[j],r[i]);for(let j=p.length-1;j>=0;j--)for(let i=0;i<j;i++)if(p[j]>>i&1)d[i]=Math.min(d[i],d[j]);return [r,d]}
let pairs=0,triples=0,zeroOverlap=0,strict=0,decomposable=0,intervalChecks=0;
function tight(r,d,L,H){for(let a=L;a<=H;a++)for(let b=a;b<=H;b++){let T=r.filter((v,i)=>v>=a&&d[i]<=b).length;if(T===b-a+1)return [a,b]}return null}
for(let tr=0;tr<90000;tr++){let n=2+rnd(7),p=Array(n).fill(0),r=[],d=[],den=rnd(80);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;for(let j=0;j<n;j++){r[j]=rnd(3)?-100:rnd(n+2)-1;d[j]=rnd(3)?100:rnd(n+2)-1}[r,d]=closure(p,r,d);
let C=[];for(let L=-1;L<=2;L++)C.push(count(p,r,d,L));let nonempty=C.map((v,i)=>v?i:-1).filter(i=>i>=0);if(nonempty.length){intervalChecks++;if(nonempty.at(-1)-nonempty[0]+1!==nonempty.length)throw Error(JSON.stringify({p,r,d,C}))}
let O=[];for(let j=0;j<3;j++){let L=j-1;if(!C[j]||!C[j+1]){O.push(0);continue}pairs++;let o=count(p,r.map(v=>v+1),d,L+1),T=tight(r,d,L+1,L+n-1);O.push(o);if(!o)zeroOverlap++;if((!o)!==!!T)throw Error(JSON.stringify({n,p,r,d,C,o,T,L}))}
for(let j=1;j<3;j++)if(C[j-1]&&C[j]&&C[j+1]){triples++;if(C[j]**2<C[j-1]*C[j+1])throw Error("nonlogconcave");if(C[j]**2>C[j-1]*C[j+1])strict++;
if(!O[j-1]||!O[j]){decomposable++;let L=j-1,T=tight(r,d,L+1,L+n-2);if(!T)throw Error(JSON.stringify({p,r,d,C,O,j,L}))}
else { // conditional release/deadline shift probabilities exact via overlap counts
let a0=O[j-1],a1=O[j];if(a0*C[j+1]>a1*C[j])throw Error("alpha");if(a0*C[j]<a1*C[j-1])throw Error("beta");
}}
}
console.log({pairs,triples,zeroOverlap,strict,decomposable,intervalChecks});