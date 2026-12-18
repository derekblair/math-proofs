"use strict";
let seed=0x4a8e6dc;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let fixtures=0,cross=0,strict=0,sub=0;
for(let tr=0;tr<10000;tr++){let n=3+rnd(7),p=Array(n).fill(0),den=rnd(75);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let y=rnd(n),z=rnd(n-1);if(z>=y)z++;let C=Array.from({length:n+2},()=>Array(n+2).fill(0)),a=[];function f(mask){if(a.length===n){let i=a.indexOf(y)+1,j=a.indexOf(z)+1;if(j>i)C[i][j-i]++;return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)){a.push(j);f(mask|1<<j);a.pop()}}f(0);
let F=C.map(a=>a.slice());for(let i=n;i>=1;i--)for(let l=1;l<=n;l++)F[i][l]+=F[i+1][l];
for(let k=1;k<n;k++)for(let l=1;l<=n-k;l++){cross++;let L=F[k+1][l]*F[k][l+1],R=F[k][l]*F[k+1][l+1];if(L<R)throw Error("isolated CPC");if(L>R)strict++;
let S=0;for(let i=k+1;i<=n;i++){let z=C[i][l]*C[k][l+1]-C[i][l+1]*C[k][l];if(z<0)throw Error("nonlocal MLR");S+=z;sub++}if(S!==L-R)throw Error("tail identity")}
fixtures++}
console.log({fixtures,cross,strict,sub});