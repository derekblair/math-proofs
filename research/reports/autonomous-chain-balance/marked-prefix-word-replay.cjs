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

let fixtures=0,pairs=0,indices=0,paired=0,lowerOnly=0,upperOnly=0,independent=0,none=0,initial=0,connectionChecks=0;
function shifted(A,B,n){for(let t=0;t<=n;t++)if(A[t]&~B[Math.min(t+1,n)])return false;return true}
function validCut(p,w,D,U,k){let n=p.length,s=prefix(w,0);return (s[k]&U)===0&&(D&~s[k])===0&&valid(p,Array(n).fill(1),w,0)}
function legalCut(p,w,D,U,k,i){if(i<1||i>=w.length)return false;let r=swap(w,i);return validCut(p,r,D,U,k)}
function connected(p,W,D,U,k){if(!W.length)return true;let M=new Map(W.map((w,i)=>[w.join(","),i])),visited=new Set([0]),q=[0];for(let pos=0;pos<q.length;pos++)for(let i=1;i<W[0].length;i++){if(!legalCut(p,W[q[pos]],D,U,k,i))continue;let t=M.get(swap(W[q[pos]],i).join(","));if(t===undefined)throw Error("word missing");if(!visited.has(t)){visited.add(t);q.push(t)}}return visited.size===W.length}
function check(p,D,U,k){p=close(p);let n=p.length,all=(1<<n)-1,rel=Array(n).fill(1),W=words(p,rel,0).filter(w=>validCut(p,w,D,U,k)),V=words(p,rel,0).filter(w=>validCut(p,w,D,U,k+1));if(!W.length||!V.length)return;
 if(!connected(p,W,D,U,k)||!connected(p,V,D,U,k+1))throw Error("disconnected");connectionChecks+=2;
 let OA=W.map(w=>prefix(w,0)),OB=V.map(v=>prefix(v,0)),found=false;
 for(let j=0;j<W.length;j++)for(let z=0;z<V.length;z++){let A=OA[j],B=OB[z];if(!shifted(A,B,n))continue;found=true;pairs++;
  let w=W[j],v=V[z];const test=(li,ui)=>{let z=li?swap(w,li):w,z2=ui?swap(v,ui):v;if(!validCut(p,z,D,U,k)||!validCut(p,z2,D,U,k+1)||!shifted(prefix(z,0),prefix(z2,0),n))throw Error(JSON.stringify({p,D,U,k,w,v,li,ui}))};
  if(legalCut(p,v,D,U,k+1,1)){test(0,1);initial++}
  for(let i=1;i<n;i++){indices++;let l=legalCut(p,w,D,U,k,i),u=legalCut(p,v,D,U,k+1,i+1),a=w[i-1],b=w[i],d=31-Math.clz32(B[i]&~A[i-1]),em=i+1<n&&a===d&&b===v[i];
   if(l&&u&&em){test(i,0);test(0,i+1);independent++}
   else if(l&&u){test(i,i+1);paired++}
   else if(l){test(i,0);lowerOnly++}
   else if(u){test(0,i+1);upperOnly++}
   else none++;
  }
 }
 if(!found)throw Error("empty shift space");fixtures++;
}
function ideal(p,s){return p.every((a,j)=>!(s&(1<<j))||(a&~s)===0)}
for(let n=2;n<=4;n++){let edges=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)edges.push([i,j]);let all=(1<<n)-1;for(let mask=0;mask<1<<edges.length;mask++){let p=Array(n).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});p=close(p);for(let D=0;D<=all;D++)if(ideal(p,D))for(let U=0;U<=all;U++)if(!(D&U)&&ideal(p,all^U))for(let k=pop(D);k<n-pop(U);k++)check(p,D,U,k)}}
for(let tr=0;tr<800;tr++){let n=3+rnd(5),p=Array(n).fill(0),den=5+rnd(80),D=rnd(1<<n),U=rnd(1<<n);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;p=close(p);for(let j=0;j<n;j++)if(D&(1<<j))D|=p[j];for(let j=0;j<n;j++)if(p[j]&U)U|=1<<j;if(D&U)continue;let low=pop(D),hi=n-pop(U);if(low>=hi)continue;let k=low+rnd(hi-low);check(p,D,U,k)}
console.log({fixtures,connectionChecks,pairs,indices,paired,lowerOnly,upperOnly,independent,none,initial});
