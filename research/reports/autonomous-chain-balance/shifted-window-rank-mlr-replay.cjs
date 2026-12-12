"use strict";
let seed=0x7b9d3a6;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function close(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];return p}
function closure(p,r,d){r=r.slice();d=d.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)r[j]=Math.max(r[j],r[i]);for(let j=p.length-1;j>=0;j--)for(let i=0;i<j;i++)if(p[j]>>i&1)d[i]=Math.min(d[i],d[j]);return [r,d]}
function words(p,r,d,L){let n=p.length,out=[],a=[];function rec(mask){let k=L+a.length;if(k===L+n){out.push(a.slice());return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)&&r[j]<=k&&k<=d[j]){a.push(j);rec(mask|1<<j);a.pop()}}rec(0);return out}
function tight(r,d,L,H){for(let a=L+1;a<H;a++)for(let b=a;b<H;b++)if(r.filter((v,i)=>v>=a&&d[i]<=b).length===b-a+1)return true;return false}
function goodRight(p,r,d,w,L,y,t){let i=t-L;if(i<0||i+1>=w.length||w[i]!==y||d[y]<t+1)return false;let v=w[i+1];return !(p[v]>>y&1)&&!(p[y]>>v&1)&&r[v]<=t}
function goodLeft(p,r,d,w,L,y,t){let i=t-L;if(i<1||i>=w.length||w[i]!==y||r[y]>t-1)return false;let v=w[i-1];return !(p[v]>>y&1)&&!(p[y]>>v&1)&&d[v]>=t}
let fixtures=0,cross=0,strict=0,conditional=0,positive=0,zeroMoves=0,tightFixtures=0,rankFibers=0,badEventChecks=0,cpc=0,strictCPC=0;
for(let tr=0;tr<50000;tr++){
 let n=2+rnd(7),p=Array(n).fill(0),r=[],d=[],den=rnd(70);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;p=close(p);for(let j=0;j<n;j++){r[j]=rnd(3)?-100:1+rnd(n-1);d[j]=rnd(3)?100:1+rnd(n-1)}[r,d]=closure(p,r,d);let A=words(p,r,d,1),B=words(p,r,d,0);if(!A.length||!B.length)continue;fixtures++;
 let T=tight(r,d,1,n)||tight(r,d,0,n-1);if(T)tightFixtures++;
 for(let y=0;y<n;y++){let aa=Array.from({length:n+1},()=>[]),bb=Array.from({length:n+1},()=>[]);for(let w of A)aa[w.indexOf(y)+1].push(w);for(let w of B)bb[w.indexOf(y)].push(w);let a=aa.map(x=>x.length),b=bb.map(x=>x.length);
 for(let i=0;i<n;i++)for(let j=i+1;j<=n;j++){cross++;let L=a[j]*b[i],R=a[i]*b[j];if(L<R)throw Error(JSON.stringify({p,r,d,y,i,j,a,b}));if(L>R)strict++}
 for(let t=1;t<n;t++)if(a[t]&&b[t])rankFibers++;
 for(let t=1;t<n-1;t++)if(a[t]&&a[t+1]&&b[t]&&b[t+1]){
  conditional++;let ar=aa[t].filter(w=>goodRight(p,r,d,w,1,y,t)).length,br=bb[t].filter(w=>goodRight(p,r,d,w,0,y,t)).length,al=aa[t+1].filter(w=>goodLeft(p,r,d,w,1,y,t+1)).length,bl=bb[t+1].filter(w=>goodLeft(p,r,d,w,0,y,t+1)).length;
  if(ar!==al||br!==bl)throw Error("swap bijection");
  if(ar*b[t]<br*a[t]||bl*a[t+1]<al*b[t+1])throw Error(JSON.stringify({p,r,d,y,t,a,b,ar,br,al,bl}));
  badEventChecks+=2;if(ar&&br)positive++;else {zeroMoves++;if(!T)throw Error("no tight but zero move")}
 }
 }
}
for(let tr=0;tr<6000;tr++){let n=3+rnd(6),p=Array(n).fill(0),den=rnd(75);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let C=Array.from({length:n},()=>Array(2*n+1).fill(0));for(let w of words(p,Array(n).fill(1),Array(n).fill(n),1)){let i=w.indexOf(x),j=w.indexOf(y);C[i][n+j-i]++}
for(let k=0;k<n-1;k++)for(let l=1;l<n-k-1;l++){cpc++;let L=C[k+1][n+l]*C[k][n+l+1],R=C[k][n+l]*C[k+1][n+l+1];if(L<R)throw Error("anchored CPC");if(L>R)strictCPC++}}
console.log({fixtures,cross,strict,conditional,badEventChecks,positive,zeroMoves,tightFixtures,rankFibers,cpc,strictCPC});