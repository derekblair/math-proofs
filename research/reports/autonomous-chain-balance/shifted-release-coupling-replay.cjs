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

let fixtures=0,pairs=0,indices=0,paired=0,lowerOnly=0,upperOnly=0,independent=0,none=0,initial=0;
function shifted(A,B,n){for(let t=0;t<=n;t++)if(A[t]&~B[Math.min(t+1,n)])return false;return true}
function check(p,rel,rev){p=close(p);let n=p.length,W=words(p,rel,0),V=words(p,rev,0);if(!V.length)return;
 let OA=W.map(w=>prefix(w,0)),OB=V.map(v=>prefix(v,0)),found=false;
 for(let j=0;j<W.length;j++)for(let k=0;k<V.length;k++){let A=OA[j],B=OB[k];if(!shifted(A,B,n))continue;found=true;pairs++;
  let w=W[j],v=V[k];const test=(li,ui)=>{let z=li?swap(w,li):w,z2=ui?swap(v,ui):v;if(!valid(p,rel,z,0)||!valid(p,rev,z2,0)||!shifted(prefix(z,0),prefix(z2,0),n))throw Error(JSON.stringify({p,rel,rev,w,v,li,ui}))};
  if(legal(p,rev,v,1)){test(0,1);initial++}
  for(let i=1;i<n;i++){indices++;let l=legal(p,rel,w,i),u=legal(p,rev,v,i+1),a=w[i-1],b=w[i],d=31-Math.clz32(B[i]&~A[i-1]),em=i+1<n&&a===d&&b===v[i];
   if(l&&u&&em){test(i,0);test(0,i+1);independent++}
   else if(l&&u){test(i,i+1);paired++}
   else if(l){test(i,0);lowerOnly++}
   else if(u){test(0,i+1);upperOnly++}
   else none++;
  }
 }
 if(!found)throw Error("empty shift space");fixtures++;
}
for(let n=2;n<=4;n++){let edges=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)edges.push([i,j]);for(let mask=0;mask<1<<edges.length;mask++){let p=Array(n).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});let rel=Array(n).fill(1),rev=rel.slice();function go(j){if(j===n){check(p,rel.slice(),rev.slice());return}for(let r=1;r<=n;r++){rel[j]=r;for(let rr of r===1?[1,2]:[r+1]){rev[j]=rr;go(j+1)}}}go(0)}}
for(let tr=0;tr<900;tr++){let n=3+rnd(5),p=Array(n).fill(0),rel=Array(n).fill(1),rev=rel.slice(),den=5+rnd(80);for(let j=0;j<n;j++){if(rnd(100)<45)rel[j]=1+rnd(n-1);rev[j]=rel[j]===1&&rnd(2)?1:rel[j]+1;for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i}check(p,rel,rev)}
console.log("shifted generator",{fixtures,pairs,indices,paired,lowerOnly,upperOnly,independent,none,initial});
