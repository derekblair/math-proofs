"use strict";
let seed=0x937aac;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function close(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];return p}
function words(p,r,d,skip=0){let n=p.length,all=(1<<n)-1,out=[],a=[];function f(s){if(s===all){out.push(a.slice());return}let k=a.length+1;for(let j=0;j<n;j++)if(!(s>>j&1)&&!(p[j]&~s)&&r[j]<=k&&k<=d[j]){a.push(j);f(s|1<<j);a.pop()}}f(skip);return out}
function pre(w,skip=0){let a=[skip];for(let x of w)a.push(a.at(-1)|1<<x);return a}
function legal(p,r,d,w,i){if(i<1||i>=w.length)return false;let a=w[i-1],b=w[i];return !(p[a]>>b&1)&&!(p[b]>>a&1)&&r[b]<=i&&i+1<=d[a]}
function swap(w,i){let v=w.slice();[v[i-1],v[i]]=[v[i],v[i-1]];return v}
function nested(A,B,n){for(let t=0;t<=n;t++)if(A[t]&~B[Math.min(t,n-1)])return false;return true}
function hole(p,r,d,w,x){let a=[-1,...w],h=w.indexOf(x)+1,n=w.length;a[h]=-1;while(h<n){let j=h+1;while(j<=n&&r[a[j]]>h)j++;if(j>n)throw Error("no hole");for(let i=h+1;i<j;i++)if((p[a[j]]>>a[i]&1)||(p[a[i]]>>a[j]&1))throw Error("comparable cross");a[h]=a[j];a[j]=-1;h=j;holeMoves++}return a.slice(1,n)}
function flow(A,B,x){let na=A.length,nb=B.length,N=na+nb+2,s=N-2,t=N-1,E=Array.from({length:N},()=>[]);function edge(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1])}for(let i=0;i<na;i++)edge(s,i,nb);for(let j=0;j<nb;j++)edge(na+j,t,na);let aa=A.map(w=>pre(w)),bb=B.map(w=>pre(w,1<<x));for(let i=0;i<na;i++)for(let j=0;j<nb;j++)if(nested(aa[i],bb[j],A[0].length))edge(i,na+j,na*nb);
let f=0;for(;;){let lev=new Int32Array(N).fill(-1),q=[s];lev[s]=0;for(let k=0;k<q.length;k++)for(let [v,c] of E[q[k]])if(c&&lev[v]<0){lev[v]=lev[q[k]]+1;q.push(v)}if(lev[t]<0)return f===na*nb;let it=new Int32Array(N);function dfs(u,c){if(u===t)return c;for(;it[u]<E[u].length;it[u]++){let e=E[u][it[u]],[v,cap,j]=e;if(cap&&lev[v]===lev[u]+1){let z=dfs(v,Math.min(c,cap));if(z){e[1]-=z;E[v][j][1]+=z;return z}}}return 0}let z;while((z=dfs(s,na*nb)))f+=z}}
let fixtures=0,flows=0,starts=0,holeMoves=0,pairs=0,indices=0,mlr=0,strict=0,skip=0;
for(let tr=0;tr<20000;tr++){let n=2+rnd(7),p=Array(n).fill(0),r=[],d=[],den=rnd(75);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;p=close(p);let min=[...Array(n).keys()].filter(x=>p[x]===0),x=min[rnd(min.length)];for(let j=0;j<n;j++){r[j]=rnd(3)?1:1+rnd(n);d[j]=rnd(3)?n:1+rnd(n)}r[x]=1;d[x]=1+rnd(n);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)r[j]=Math.max(r[j],r[i]);for(let j=n-1;j>=0;j--)for(let i=0;i<j;i++)if(p[j]>>i&1)d[i]=Math.min(d[i],d[j]);let A=words(p,r,d),B=words(p,r,d,1<<x);if(!A.length||!B.length)continue;fixtures++;
let bs=new Set(B.map(w=>w.join(",")));for(let w of A){let v=hole(p,r,d,w,x);if(!bs.has(v.join(","))||!nested(pre(w),pre(v,1<<x),n))throw Error("hole");starts++}
for(let y=0;y<n;y++)if(y!==x){let a=Array(n+1).fill(0),b=a.slice();for(let w of A)a[w.indexOf(y)+1]++;for(let w of B)b[w.indexOf(y)+1]++;for(let i=1;i<n;i++)for(let j=i+1;j<=n;j++){mlr++;if(a[j]*b[i]<a[i]*b[j])throw Error(JSON.stringify({p,r,d,x,y,a,b,i,j}));if(a[j]*b[i]>a[i]*b[j])strict++}}
if(A.length*B.length>150000){skip++;continue}
if(A.length*B.length<=25000){if(!flow(A,B,x))throw Error("no flow");flows++}
let aa=A.map(w=>pre(w)),bb=B.map(w=>pre(w,1<<x));for(let k=0;k<A.length;k++)for(let l=0;l<B.length;l++)if(nested(aa[k],bb[l],n)){pairs++;let w=A[k],v=B[l],P=aa[k],Q=bb[l];const test=(i,j)=>{let a=i?swap(w,i):w,b=j?swap(v,j):v;if(!nested(pre(a),pre(b,1<<x),n))throw Error("not nested")};
for(let i=1;i<n;i++){indices++;let a=legal(p,r,d,w,i),b=legal(p,r,d,v,i),extra=31-Math.clz32(Q[i-1]&~P[i-1]),em=i<n-1&&w[i-1]===extra&&w[i]===v[i-1];if(a&&b&&em){test(i,0);test(0,i)}else if(a&&b)test(i,i);else if(a)test(i,0);else if(b)test(0,i)}}
}
console.log({fixtures,flows,starts,holeMoves,pairs,indices,mlr,strict,skip});