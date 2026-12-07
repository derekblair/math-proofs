"use strict";
let seed=0x1984cfa;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function close(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];return p}
function closure(p,r,d){r=r.slice();d=d.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)r[j]=Math.max(r[j],r[i]);for(let j=p.length-1;j>=0;j--)for(let i=0;i<j;i++)if(p[j]>>i&1)d[i]=Math.min(d[i],d[j]);return [r,d]}
function words(p,r,d,L=1,H=L+p.length-1){let n=p.length,out=[],a=[];function rec(s){let k=L+a.length;if(k>H){out.push(a.slice());return}for(let j=0;j<n;j++)if(!(s>>j&1)&&!(p[j]&~s)&&r[j]<=k&&k<=d[j]){a.push(j);rec(s|1<<j);a.pop()}}rec(0);return out}
function prefix(w){let a=[0];for(let j of w)a.push(a.at(-1)|1<<j);return a}
function shifted(A,B,n){for(let t=0;t<=n;t++)if(A[t]&~B[Math.min(t+1,n)])return false;return true}
function swap(w,i){let v=w.slice();[v[i-1],v[i]]=[v[i],v[i-1]];return v}
function legal(p,r,d,w,i,L){if(i<1||i>=w.length)return false;let a=w[i-1],b=w[i],k=L+i-1;return !(p[b]>>a&1)&&!(p[a]>>b&1)&&r[b]<=k&&k+1<=d[a]}
function conn(p,r,d,W,L){let M=new Set(W.map(w=>w.join(","))),v=new Set([W[0].join(",")]),q=[W[0]];for(let pos=0;pos<q.length;pos++)for(let i=1;i<W[0].length;i++){if(!legal(p,r,d,q[pos],i,L))continue;let t=swap(q[pos],i);if(!M.has(t.join(",")))throw Error("bad legal");if(!v.has(t.join(","))){v.add(t.join(","));q.push(t)}}return v.size===W.length}
function tight(r,d,L,H){for(let a=L+1;a<H;a++)for(let b=a;b<H;b++){let T=[];for(let y=0;y<r.length;y++)if(r[y]>=a&&d[y]<=b)T.push(y);if(T.length===b-a+1)return {a,b,T}}return null}
function sub(p,S){return S.map(y=>S.reduce((a,x,i)=>a|((p[y]>>x&1)<<i),0))}
function hole(p,r,d,A){let n=A.length,w=[-1,...A],h=0;while(h<n){let j=h+1;while(j<=n&&r[w[j]]>h)j++;if(j>n)throw Error("no hole path");let y=w[j];for(let i=h+1;i<j;i++)if((p[y]>>w[i]&1)||(p[w[i]]>>y&1))throw Error("hole comparable");w[h]=y;w[j]=-1;h=j;holeMoves++}return w.slice(0,n)}
let fixtures=0,leaves=0,reductions=0,products=0,starts=0,holeMoves=0,pairs=0,indices=0,initial=0,connected=0,firstLinks=0,maxDepth=0;
function verify(p0,r0,d0,depth=0){let p=close(p0),[r,d]=closure(p,r0,d0),n=p.length,A=words(p,r,d,1,n),B=words(p,r,d,0,n-1);if(!A.length||!B.length)return;
 if(A.length*B.length>300000)return;fixtures++;maxDepth=Math.max(maxDepth,depth);
 let bm=new Set(B.map(w=>w.join(",")));for(let a of A){let b=hole(p,r,d,a);if(!bm.has(b.join(","))||!shifted(prefix(a),prefix(b),n))throw Error(JSON.stringify({p,r,d,a,b,why:"hole"}));starts++}
 let T=tight(r,d,1,n)||tight(r,d,0,n-1);
 if(T){reductions++;let {a,b}=T,S=[...Array(n).keys()].filter(x=>!T.T.includes(x)),I=T.T,L=b-a+1,q=sub(p,S),z=sub(p,I);
  let rr=S.map(y=>{let v=r[y];if(I.some(x=>p[y]>>x&1))v=Math.max(v,b+1);return v<a?v:v>b?v-L:a}),dd=S.map(y=>{let v=d[y];if(I.some(x=>p[x]>>y&1))v=Math.min(v,a-1);return v<a?v:v>b?v-L:a-1});
  let inner=words(z,I.map(x=>r[x]),I.map(x=>d[x]),a,b),AA=words(q,rr,dd,1,n-L),BB=words(q,rr,dd,0,n-L-1);
  if(!inner.length||!AA.length||!BB.length||A.length!==inner.length*AA.length||B.length!==inner.length*BB.length)throw Error(JSON.stringify({p,r,d,T,rr,dd,A:A.length,B:B.length,inner:inner.length,AA:AA.length,BB:BB.length}));
  for(let [W,C,start] of [[A,AA,1],[B,BB,0]]){let M=new Set(W.map(w=>w.join(",")));for(let c of C)for(let z of inner){let out=[],j=0,k=0;for(let i=start;i<start+n;i++)out.push(i>=a&&i<=b?I[z[k++]]:S[c[j++]]);if(!M.has(out.join(",")))throw Error("factorization");products++}}
  verify(q,rr,dd,depth+1);return;
 }
 leaves++;if(!conn(p,r,d,A,1)||!conn(p,r,d,B,0))throw Error(JSON.stringify({p,r,d,why:"disc"}));connected+=2;
 for(let [W,L] of [[A,1],[B,0]]){let z=[...Array(n).keys()].filter(y=>r[y]<=L).sort((x,y)=>d[x]-d[y]||x-y)[0];if(!W.some(w=>w[0]===z))throw Error("z");for(let x of new Set(W.map(w=>w[0])))if(x!==z){if(!W.some(w=>w[0]===x&&w[1]===z))throw Error("first-link");firstLinks++}}
 let OA=A.map(prefix),OB=B.map(prefix);
 for(let j=0;j<A.length;j++)for(let k=0;k<B.length;k++)if(shifted(OA[j],OB[k],n)){pairs++;let w=A[j],v=B[k],P=OA[j],Q=OB[k];
 let test=(li,ui)=>{let x=li?swap(w,li):w,y=ui?swap(v,ui):v;if(!shifted(prefix(x),prefix(y),n))throw Error("not nested")};
 if(legal(p,r,d,v,1,0)){test(0,1);initial++}
 for(let i=1;i<n;i++){indices++;let l=legal(p,r,d,w,i,1),u=legal(p,r,d,v,i+1,0),a=w[i-1],b=w[i],extra=31-Math.clz32(Q[i]&~P[i-1]),em=i+1<n&&a===extra&&b===v[i];if(l&&u&&em){test(i,0);test(0,i+1)}else if(l&&u)test(i,i+1);else if(l)test(i,0);else if(u)test(0,i+1)}
 }
}
for(let tr=0;tr<22000;tr++){let n=2+rnd(7),p=Array(n).fill(0),r=[],d=[],den=rnd(80);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;for(let i=0;i<n;i++){r[i]=rnd(3)?-100:1+rnd(n-1);d[i]=rnd(3)?100:1+rnd(n-1)}verify(p,r,d)}
console.log({fixtures,leaves,reductions,products,starts,holeMoves,pairs,indices,initial,connected,firstLinks,maxDepth});
