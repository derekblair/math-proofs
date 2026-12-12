"use strict";
let seed=0x1569ada;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function close(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];return p}
function words(p){let n=p.length,W=[],a=[];function f(mask){if(a.length===n){W.push(a.slice());return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)){a.push(j);f(mask|1<<j);a.pop()}}f(0);return W}
let fixtures=0,nontrivial=0,cross=0,strict=0,literalCounts=0;
function check(p,x,y,z){p=close(p);let n=p.length,Q=[...Array(n).keys()].filter(i=>i!==x),q=Q.map(i=>Q.reduce((a,j,k)=>a|((p[i]>>j&1)<<k),0)),W=words(q).map(w=>w.map(j=>Q[j])),lo=-1,hi=-1;
for(let w of W){let a=1,b=n;for(let i=0;i<w.length;i++){let j=w[i];if(p[x]>>j&1)a=Math.max(a,i+2);if(p[j]>>x&1)b=Math.min(b,i+1)}if(lo<0){lo=a;hi=b}else if(lo!==a||hi!==b)return}
fixtures++;if(lo<hi&&!(lo===1&&hi===n))nontrivial++;let C=Array.from({length:n+1},()=>Array(n+1).fill(0));for(let w of W){let i=w.indexOf(y)+1,j=w.indexOf(z)+1;if(j>i)C[i][j-i]++}
let F=Array.from({length:n+1},()=>Array(n+1).fill(0));for(let k=1;k<n;k++)for(let l=1;l<n;l++)for(let i=k+lo-1;i<=Math.min(n-1,k+hi-1);i++)F[k][l]+=C[i][l];
let G=Array.from({length:n+1},()=>Array(n+1).fill(0));for(let w of words(p)){let a=w.indexOf(x),b=w.indexOf(y),c=w.indexOf(z);if(a<b&&b<c)G[b-a][c-b]++}
if(JSON.stringify(F)!==JSON.stringify(G))throw Error(JSON.stringify({p,x,y,z,lo,hi,F,G}));literalCounts++;
for(let k=1;k<n;k++)for(let l=1;l<n;l++){cross++;let L=F[k+1][l]*F[k][l+1],R=F[k][l]*F[k+1][l+1];if(L<R)throw Error("CPC");if(L>R)strict++}}
for(let tr=0;tr<8000;tr++){let n=4+rnd(5),p=Array(n).fill(0),den=rnd(75);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let z=rnd(n-2);for(let j of [x,y].sort((a,b)=>a-b))if(z>=j)z++;check(p,x,y,z)}
for(let tr=0;tr<2000;tr++){let n=5+rnd(4),p=Array(n).fill(0),x=rnd(n),lo=rnd(x+1),hi=x+1+rnd(n-x),group=i=>i===x?1:i<lo?0:i>=hi?2:1;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(group(i)<group(j)||(group(i)===group(j)&&i!==x&&j!==x&&rnd(100)<35))p[j]|=1<<i;let y=rnd(n-1);if(y>=x)y++;let z=rnd(n-2);for(let j of [x,y].sort((a,b)=>a-b))if(z>=j)z++;check(p,x,y,z)}
console.log({fixtures,nontrivial,cross,strict,literalCounts});