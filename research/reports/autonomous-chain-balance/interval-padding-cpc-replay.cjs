"use strict";let seed=0x45a8f;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function words(p){let n=p.length,W=[],a=[];function f(m){if(a.length===n){W.push(a.slice());return}for(let j=0;j<n;j++)if(!(m>>j&1)&&!(p[j]&~m)){a.push(j);f(m|1<<j);a.pop()}}f(0);return W}
function bin(n,k){if(k<0||n<k)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return Math.round(v)}
function close(p){p=p.slice();for(let pass=0;pass<p.length;pass++)for(let j=0;j<p.length;j++)for(let i=0;i<p.length;i++)if(p[j]>>i&1)p[j]|=p[i];return p}
function counts(p,x,y,z){let n=p.length,F=Array.from({length:n+2},()=>Array(n+2).fill(0));for(let w of words(p)){let a=w.indexOf(x),b=w.indexOf(y),c=w.indexOf(z);if(a<b&&b<c)F[b-a][c-b]++}return F}
let fixtures=0,countChecks=0,nonzero=0,minorChecks=0;
for(let tr=0;tr<3500;tr++){let n=3+rnd(5),u=rnd(3),v=rnd(3);if(n+u+v>9)continue;let p=Array(n).fill(0),den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let z=rnd(n-2);for(let i of [x,y].sort((a,b)=>a-b))if(z>=i)z++;
let U=Array(u).fill(0),V=Array(v).fill(0);for(let j=0;j<u;j++)for(let i=0;i<j;i++)if(rnd(2))U[j]|=1<<i;for(let j=0;j<v;j++)for(let i=0;i<j;i++)if(rnd(2))V[j]|=1<<i;let P=[...p,...U.map(w=>w<<n),...V.map(w=>w<<(n+u))];for(let i=0;i<u;i++){P[n+i]|=1<<x;P[y]|=1<<(n+i)}for(let i=0;i<v;i++){P[n+u+i]|=1<<y;P[z]|=1<<(n+u+i)}P=close(P);
let A=counts(p,x,y,z),B=counts(P,x,y,z),eu=words(U).length,ev=words(V).length,N=P.length;fixtures++;
for(let k=1;k<N;k++)for(let l=1;l<N;l++){let expected=k>u&&l>v?(A[k-u]?.[l-v]??0)*eu*ev*bin(k-1,u)*bin(l-1,v):0;if(B[k][l]!==expected)throw Error(JSON.stringify({p,P,x,y,z,u,v,k,l,B:B[k][l],expected}));countChecks++;if(expected)nonzero++}
for(let k=u+1;k<N-1;k++)for(let l=v+1;l<N-1;l++){let a=(A[k-u+1]?.[l-v]??0)*(A[k-u]?.[l-v+1]??0)-(A[k-u]?.[l-v]??0)*(A[k-u+1]?.[l-v+1]??0);let b=B[k+1][l]*B[k][l+1]-B[k][l]*B[k+1][l+1];if(Math.sign(a)!==Math.sign(b))throw Error("minor sign");minorChecks++}
}
console.log({fixtures,countChecks,nonzero,minorChecks});