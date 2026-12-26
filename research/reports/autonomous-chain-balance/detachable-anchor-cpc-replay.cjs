"use strict";let seed=0x91b52d;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function words(p){let n=p.length,W=[],a=[];function rec(mask){if(a.length===n){W.push(a.slice());return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)){a.push(j);rec(mask|1<<j);a.pop()}}rec(0);return W}
function bin(n,k){if(k<0||n<k)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return Math.round(v)}
function close(p){p=p.slice();for(let pass=0;pass<p.length;pass++)for(let j=0;j<p.length;j++)for(let i=0;i<p.length;i++)if(p[j]>>i&1)p[j]|=p[i];return p}
let fixtures=0,strict=0,cross=0,kernels=0,tailWeights=0;
for(let r=0;r<8;r++)for(let a=0;a<6;a++)for(let b=a;b<7;b++)for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=0;k<12;k++)for(let kk=k+1;kk<12;kk++){let K=(k,i)=>i-k>=a&&i-k<=b?bin(i-k+r,r):0;let D=K(k,i)*K(kk,j)-K(k,j)*K(kk,i);if(D<0)throw Error("kernel");kernels++}
for(let s=0;s<8;s++)for(let q=3;q<12;q++)for(let i=1;i<q;i++)for(let j=i+1;j<=q;j++)for(let l=1;l<q;l++)for(let ll=l+1;ll<=q;ll++){let H=(i,l)=>i+l<=q?bin(q-i-l+s,s):0;if(H(i,ll)*H(j,l)<H(i,l)*H(j,ll))throw Error("tail weight");tailWeights++}
for(let tr=0;tr<3000;tr++){let q=3+rnd(4),r=rnd(3),s=rnd(3);if(q+r+s+1>9)continue;let p=Array(q).fill(0),den=rnd(75);for(let j=0;j<q;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let y=rnd(q),z=rnd(q-1);if(z>=y)z++;let x=q,lo=1,hi=q+1;
 // Random constant insertion interval produced by an ordinal sum cut.
 if(rnd(3)===0){let a=rnd(q+1),b=a+rnd(q-a+1);lo=a+1;hi=b+1;let group=i=>i<a?0:i<b?1:2;for(let j=0;j<q;j++)for(let i=0;i<j;i++)if(group(i)<group(j))p[j]|=1<<i;}
 let rp=Array(r).fill(0),sp=Array(s).fill(0);for(let j=0;j<r;j++)for(let i=0;i<j;i++)if(rnd(2))rp[j]|=1<<i;for(let j=0;j<s;j++)for(let i=0;i<j;i++)if(rnd(2))sp[j]|=1<<i;let er=words(rp).length,es=words(sp).length;
 let n=q+r+s+1,P=Array(n).fill(0);for(let j=0;j<q;j++)P[j]=p[j];for(let j=0;j<lo-1;j++)P[x]|=1<<j;for(let j=hi-1;j<q;j++)P[j]|=1<<x;
 for(let j=0;j<r;j++){P[q+1+j]=rp[j]<<(q+1);P[x]|=1<<(q+1+j)}for(let j=0;j<s;j++){P[q+1+r+j]=(sp[j]<<(q+1+r))|1<<z;}
 P=close(P);let C=Array.from({length:q+2},()=>Array(q+2).fill(0)),F=Array.from({length:n+2},()=>Array(n+2).fill(0)),G=F.map(a=>a.slice());
 for(let w of words(p)){let i=w.indexOf(y)+1,j=w.indexOf(z)+1;if(j>i)C[i][j-i]++}
 for(let k=1;k<n;k++)for(let l=1;l<n;l++)for(let i=1;i<=q;i++)if(i-k>=lo-1&&i-k<=hi-1&&i+l<=q)F[k][l]+=C[i][l]*bin(i-k+r,r)*bin(q-i-l+s,s)*er*es;
 for(let w of words(P)){let a=w.indexOf(x),b=w.indexOf(y),c=w.indexOf(z);if(a<b&&b<c)G[b-a][c-b]++}
 if(JSON.stringify(F)!==JSON.stringify(G))throw Error(JSON.stringify({q,r,s,p,P,y,z,lo,hi,F,G}));fixtures++;
 for(let k=1;k<n;k++)for(let l=1;l<n;l++){cross++;let D=F[k+1][l]*F[k][l+1]-F[k][l]*F[k+1][l+1];if(D<0)throw Error("CPC");if(D>0)strict++}
}
console.log({fixtures,cross,strict,kernels,tailWeights});