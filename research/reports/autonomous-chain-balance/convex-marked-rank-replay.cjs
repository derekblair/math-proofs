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


let fixtures=0,pairs=0,indices=0,initial=0,checks=0,markers=0,markerPairs=0,commonStarts=0;
function shifted(A,B,n){for(let t=0;t<=n;t++)if(A[t]&~B[Math.min(t+1,n)])return false;return true}
function validWin(p,w,r,d){return valid(p,r,w,0)&&w.every((y,i)=>i+1<=d[y])}
function legalWin(p,w,r,d,i){return i>0&&i<w.length&&validWin(p,swap(w,i),r,d)}
function connected(p,W,r,d){let M=new Map(W.map((w,i)=>[w.join(","),i])),visited=new Set([0]),q=[0];for(let pos=0;pos<q.length;pos++)for(let i=1;i<W[0].length;i++){if(!legalWin(p,W[q[pos]],r,d,i))continue;let t=M.get(swap(W[q[pos]],i).join(","));if(t===undefined)throw Error("word missing");if(!visited.has(t)){visited.add(t);q.push(t)}}return visited.size===W.length}
function check(p,D,U,r,d,verifyMarks){p=close(p);let n=p.length;
 let s=r.map((v,y)=>v+((U>>y)&1)),e=d.map((v,y)=>v+((D>>y)&1));
 let W=words(p,r,0).filter(w=>validWin(p,w,r,d)),V=words(p,s,0).filter(w=>validWin(p,w,s,e));
 if(!W.length||!V.length||W.length*V.length>250000)return;
 if(!connected(p,W,r,d)||!connected(p,V,s,e))throw Error("disconnected");checks+=2;
 let canonical=[...Array(n).keys()].filter(y=>D>>y&1).sort((x,y)=>d[x]-d[y]||x-y).concat([...Array(n).keys()].filter(y=>!((D|U)>>y&1)),[...Array(n).keys()].filter(y=>U>>y&1).sort((x,y)=>r[x]-r[y]||x-y));
 if(!validWin(p,canonical,r,d)||!validWin(p,canonical,s,e))throw Error(JSON.stringify({p,D,U,r,d,canonical}));commonStarts++;
 let OA=W.map(w=>prefix(w,0)),OB=V.map(v=>prefix(v,0)),found=false;
 for(let j=0;j<W.length;j++)for(let z=0;z<V.length;z++){let A=OA[j],B=OB[z];if(!shifted(A,B,n))continue;found=true;pairs++;
  let w=W[j],v=V[z];if(verifyMarks){verifyMarks(w,v);markerPairs++}
  const test=(li,ui)=>{let z=li?swap(w,li):w,z2=ui?swap(v,ui):v;if(!validWin(p,z,r,d)||!validWin(p,z2,s,e)||!shifted(prefix(z,0),prefix(z2,0),n))throw Error(JSON.stringify({p,D,U,r,d,w,v,li,ui}))};
  if(legalWin(p,v,s,e,1)){test(0,1);initial++}
  for(let i=1;i<n;i++){indices++;let l=legalWin(p,w,r,d,i),u=legalWin(p,v,s,e,i+1),a=w[i-1],b=w[i],extra=31-Math.clz32(B[i]&~A[i-1]),em=i+1<n&&a===extra&&b===v[i];
   if(l&&u&&em){test(i,0);test(0,i+1)}else if(l&&u)test(i,i+1);else if(l)test(i,0);else if(u)test(0,i+1);
  }
 }
 if(!found)throw Error("empty shift space");fixtures++;if(verifyMarks)markers++;
}
function ideal(p,s){return p.every((a,j)=>!(s&(1<<j))||(a&~s)===0)}
for(let tr=0;tr<2600;tr++){
 let n=2+rnd(6),p=Array(n).fill(0),den=5+rnd(85),D=rnd(1<<n),U=rnd(1<<n);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;p=close(p);
 for(let j=0;j<n;j++)if(D&(1<<j))D|=p[j];for(let j=0;j<n;j++)if(p[j]&U)U|=1<<j;if(D&U)continue;
 let r=Array(n).fill(1),d=Array(n).fill(n);
 for(let y=0;y<n;y++){if(D>>y&1)d[y]=1+rnd(n-1);if(U>>y&1)r[y]=1+rnd(n-1)}
 for(let j=n-1;j>=0;j--)for(let i=0;i<j;i++)if((p[j]>>i&1)&&(D>>j&1))d[i]=Math.min(d[i],d[j]);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if((p[j]>>i&1)&&(U>>i&1))r[j]=Math.max(r[j],r[i]);
 check(p,D,U,r,d);
}
// Mark order-convex subsets and simultaneous adjacent rank-vector shifts.
for(let tr=0;tr<5000;tr++){
 let N=4+rnd(5),p=Array(N).fill(0),den=rnd(75);for(let j=0;j<N;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;p=close(p);
 let M=rnd(1<<N),S=[...Array(N).keys()].filter(x=>M>>x&1),Q=[...Array(N).keys()].filter(x=>!(M>>x&1));if(S.length<2||Q.length<2)continue;
 if(Q.some(y=>S.some(x=>p[y]>>x&1)&&S.some(x=>p[x]>>y&1)))continue;
 // choose a random extension to provide feasible lower ranks; last marker must not occupy N.
 let w=[],mask=0;while(w.length<N){let a=[...Array(N).keys()].filter(x=>!(mask>>x&1)&&!(p[x]&~mask));let x=a[rnd(a.length)];w.push(x);mask|=1<<x}
 S=w.filter(x=>M>>x&1);let K=S.map(x=>w.indexOf(x)+1);if(K.at(-1)===N)continue;
 let m=Q.length,q=Q.map(y=>Q.reduce((a,x,i)=>a|((p[y]>>x&1)<<i),0)),D=0,U=0,r=Array(m).fill(1),d=Array(m).fill(m);
 for(let j=0;j<m;j++)for(let i=0;i<S.length;i++){if(p[S[i]]>>Q[j]&1){D|=1<<j;d[j]=Math.min(d[j],K[i]-i-1)}if(p[Q[j]]>>S[i]&1){U|=1<<j;r[j]=Math.max(r[j],K[i]-i)}}
 if(D&U)throw Error("convex overlap");
 const insert=(word,off)=>{let full=[],j=0,k=0;for(let i=1;i<=N;i++)full.push(k<S.length&&K[k]+off===i?S[k++]:Q[word[j++]]);return full};
 check(q,D,U,r,d,(a,b)=>{let A=insert(a,0),B=insert(b,1);if(!valid(p,Array(N).fill(1),A,0)||!valid(p,Array(N).fill(1),B,0)||!shifted(prefix(A,0),prefix(B,0),N))throw Error(JSON.stringify({p,S,K,A,B}))})
}
console.log({fixtures,checks,commonStarts,pairs,indices,initial,markers,markerPairs});
