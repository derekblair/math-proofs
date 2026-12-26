"use strict";
let seed=0x9365a87f;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
function close(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]&(1<<i))p[j]|=p[i];return p}
function words(p,rel,skip){let n=p.length,all=(1<<n)-1,out=[];function rec(s,w){if(s===all){out.push(w);return}
 for(let j=0;j<n;j++)if(!(s&(1<<j))&&(p[j]&~s)===0&&rel[j]<=w.length+1)rec(s|(1<<j),[...w,j]);}
 rec(skip,[]);return out}
function prefix(w,skip){let a=[skip];for(let j of w)a.push(a.at(-1)|(1<<j));return a}
function nested(A,B,n){for(let t=0;t<=n;t++)if(A[Math.min(t,A.length-1)]&~B[Math.min(t,B.length-1)])return false;return true}
function legal(p,rel,w,i){if(i<1||i>=w.length)return false;let a=w[i-1],b=w[i];return !(p[b]&(1<<a))&&!(p[a]&(1<<b))&&rel[b]<=i}
function swap(w,i){let v=w.slice();[v[i-1],v[i]]=[v[i],v[i-1]];return v}
function valid(p,rel,w,skip){let s=skip;for(let i=0;i<w.length;i++){let j=w[i],b=1<<j;if((s&b)||(p[j]&~s)||rel[j]>i+1)return false;s|=b}return s===(1<<p.length)-1}
let pairFixtures=0,pairs=0,indices=0,paired=0,lowerOnly=0,upperOnly=0,independent=0,none=0;
function localCheck(p,rel,x){p=close(p);let n=p.length,X=1<<x,W=words(p,rel,0),V=words(p,rel,X);if(!V.length)return;let prefixW=W.map(w=>prefix(w,0)),prefixV=V.map(v=>prefix(v,X));let found=false;
 for(let j=0;j<W.length;j++)for(let k=0;k<V.length;k++){let A=prefixW[j],B=prefixV[k];if(!nested(A,B,n))continue;found=true;pairs++;
   let w=W[j],v=V[k];for(let i=1;i<n;i++){indices++;let l=legal(p,rel,w,i),u=legal(p,rel,v,i),a=w[i-1],b=w[i],dmask=B[i-1]&~A[i-1],d=31-Math.clz32(dmask),emode=i<v.length&&a===d&&b===v[i-1];
     if(pop(dmask)!==1)throw Error("extra label");
     const test=(ls,us)=>{let z=ls?swap(w,i):w,z2=us?swap(v,i):v;if(!valid(p,rel,z,0)||!valid(p,rel,z2,X)||!nested(prefix(z,0),prefix(z2,X),n))throw Error(JSON.stringify({p,rel,x,w,v,i,ls,us,d,emode}));};
     if(l&&u&&emode){test(true,false);test(false,true);independent++}
     else if(l&&u){test(true,true);paired++}
     else if(l){test(true,false);lowerOnly++}
     else if(u){test(false,true);upperOnly++}
     else none++;
   }
 }
 if(!found)throw Error("empty nested space");pairFixtures++;
}
for(let n=2;n<=4;n++){let edges=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)edges.push([i,j]);for(let mask=0;mask<1<<edges.length;mask++){let p=Array(n).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});let rel=Array(n).fill(1);function go(j){if(j===n){localCheck(p,rel.slice(),0);return}for(let r=1;r<=n;r++){rel[j]=r;go(j+1)}}go(1)}}
for(let tr=0;tr<1800;tr++){let n=3+rnd(5),density=5+rnd(80),p=Array(n).fill(0),rel=Array(n).fill(1);for(let j=1;j<n;j++){if(rnd(100)<60)rel[j]=1+rnd(n-1);for(let i=0;i<j;i++)if(rnd(100)<density)p[j]|=1<<i}localCheck(p,rel,0)}
console.log("local generators",{pairFixtures,pairs,indices,paired,lowerOnly,upperOnly,independent,none});
let dpFixtures=0,dpTests=0,strict=0;
function dpCheck(p,rel){p=close(p);let n=p.length,all=(1<<n)-1,M=new Map();
 function count(s,t){if(s===all)return 1n;let key=s*(n+1)+t;if(M.has(key))return M.get(key);let v=0n;for(let j=0;j<n;j++)if(!(s&(1<<j))&&(p[j]&~s)===0&&rel[j]<=t+1)v+=count(s|(1<<j),t+1);M.set(key,v);return v}
 let A=count(0,0),B=count(1,0);if(!A||!B)return;let C=count(2,1),D=count(3,1);if(A*D<B*C)throw Error("conditional choice inequality");if(A*D>B*C)strict++;dpFixtures++;dpTests++;
}
for(let n=3;n<=5;n++){let edges=[];for(let j=2;j<n;j++)for(let i=0;i<j;i++)edges.push([i,j]);for(let mask=0;mask<1<<edges.length;mask++){let p=Array(n).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});let rel=Array(n).fill(1);function go(j){if(j===n){dpCheck(p,rel.slice());return}for(let r=1;r<=n;r++){rel[j]=r;go(j+1)}}go(2)}}
seed=0x5e12c822;for(let tr=0;tr<30000;tr++){let n=4+rnd(8),den=rnd(55),p=Array(n).fill(0),rel=Array(n).fill(1);for(let j=2;j<n;j++){if(rnd(100)<65)rel[j]=1+rnd(Math.max(1,n-2));for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i}dpCheck(p,rel)}
console.log("release first-choice",{dpFixtures,dpTests,strict});
