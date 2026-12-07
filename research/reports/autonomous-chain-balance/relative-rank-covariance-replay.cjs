"use strict";
let seed=0x4e678922;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let tests=0,positive=0,examples=[],tailTests=0,fixtures=0;
for(let tr=0;tr<1600;tr++){
 let n=3+rnd(6),p=Array(n).fill(0),den=rnd(65);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;
 let W=0n,S=Array(n).fill(0n),S2=S.slice(),cross=Array.from({length:n},()=>Array(n).fill(0n)),hist=Array.from({length:n},()=>Array.from({length:n},()=>Array.from({length:n+1},()=>Array(2*n+1).fill(0n))));
 let r=Array(n).fill(0);
 function rec(m,k){
  if(m===(1<<n)-1){W++;for(let x=0;x<n;x++){let a=BigInt(r[x]);S[x]+=a;S2[x]+=a*a;for(let y=0;y<n;y++)if(x!==y){let b=BigInt(r[y]);cross[x][y]+=a*b;hist[x][y][r[x]][r[y]-r[x]+n]++}}return}
  for(let i=0;i<n;i++)if(!(m&(1<<i))&&!(p[i]&~m)){r[i]=k;rec(m|(1<<i),k+1)}
 }
 rec(0,1);
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){
  let v=W*S2[x]-S[x]*S[x],u=W*S2[y]-S[y]*S[y],c=W*cross[x][y]-S[x]*S[y];
  if(c>(v<u?v:u))throw Error("cov bound");tests++;
  if(c>0n){positive++;if(examples.length<2&&v!==u)examples.push({p,x,y,W:String(W),v:String(v),u:String(u),c:String(c)})}
  for(let [a,b] of [[x,y],[y,x]]){let last=null;for(let k=1;k<=n;k++){let h=hist[a][b][k],sum=h.reduce((a,b)=>a+b,0n);if(!sum)continue;if(last){for(let d=0;d<h.length;d++){let ca=h.slice(d).reduce((a,b)=>a+b,0n),cb=last.h.slice(d).reduce((a,b)=>a+b,0n);if(ca*last.sum>cb*sum)throw Error("tail fails");tailTests++}}last={h,sum}}}
 }
 fixtures++;
}
console.log({fixtures,tests,positive,tailTests,examples});
