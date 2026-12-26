"use strict";
function allWords(p){let n=p.length,W=[],a=[];function f(mask){if(a.length===n){W.push(a.slice());return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)){a.push(j);f(mask|1<<j);a.pop()}}f(0);return W}
function conn(W){let S=new Set(W.map(w=>w.join(","))),q=[W[0]],V=new Set([W[0].join(",")]);for(let k=0;k<q.length;k++)for(let i=0;i<q[k].length-1;i++){let w=q[k].slice();[w[i],w[i+1]]=[w[i+1],w[i]];let key=w.join(",");if(S.has(key)&&!V.has(key)){V.add(key);q.push(w)}}return V.size===W.length}
function flow(A,B){let n=A.length,m=B.length,N=n+m+2,s=N-2,t=N-1,E=Array.from({length:N},()=>[]);function edge(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1])}
for(let i=0;i<n;i++)edge(s,i,m);for(let j=0;j<m;j++)edge(n+j,t,n);const rank=w=>w.reduce((a,y,i)=>(a[y]=i,a),[]);let aa=A.map(rank),bb=B.map(rank);
for(let i=0;i<n;i++)for(let j=0;j<m;j++)if(aa[i].every((v,y)=>bb[j][y]<=v+1))edge(i,n+j,n*m);
let f=0;for(;;){let lev=new Int32Array(N).fill(-1),q=[s];lev[s]=0;for(let k=0;k<q.length;k++)for(let [v,c] of E[q[k]])if(c&&lev[v]<0){lev[v]=lev[q[k]]+1;q.push(v)}if(lev[t]<0)return f===n*m;
let it=new Int32Array(N);function dfs(u,c){if(u===t)return c;for(;it[u]<E[u].length;it[u]++){let e=E[u][it[u]],[v,cap,j]=e;if(cap&&lev[v]===lev[u]+1){let z=dfs(v,Math.min(c,cap));if(z){e[1]-=z;E[v][j][1]+=z;return z}}}return 0}let a;while((a=dfs(s,n*m)))f+=a;}}
let profiles=0,feasible=0,flows=0,connChecks=0,nonConn=0;
for(let n=1;n<=4;n++){let ev=[];for(let j=0;j<n;j++)for(let i=0;i<j;i++)ev.push([i,j]);let int=[];for(let a=0;a<=n;a++)for(let b=a;b<=n;b++)int.push([a,b]);for(let mask=0;mask<1<<ev.length;mask++){let p=Array(n).fill(0);ev.forEach(([i,j],k)=>{if(mask>>k&1)p[j]|=1<<i});for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];let W=allWords(p),r=[],d=[];
function check(){profiles++;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(p[j]>>i&1&&(r[i]>r[j]||d[i]>d[j]))return;
let A=W.filter(w=>w.every((x,i)=>r[x]<=i+1&&i+1<=d[x])),B=W.filter(w=>w.every((x,i)=>r[x]<=i&&i<=d[x]));
for(let [V,L] of [[A,1],[B,0]])if(V.length){feasible++;let tight=false;for(let a=L+1;a<L+n-1;a++)for(let b=a;b<L+n-1;b++)if(r.filter((v,i)=>v>=a&&d[i]<=b).length===b-a+1)tight=true;
if(!tight){connChecks++;if(!conn(V))throw Error(JSON.stringify({p,r,d,V,L,why:"disconnected without tight"}))}else if(!conn(V))nonConn++}
if(A.length&&B.length){flows++;if(!flow(A,B))throw Error(JSON.stringify({p,r,d,A,B,why:"no flow"}))}}
function rec(i){if(i===n){check();return}for(let [a,b] of int){r[i]=a;d[i]=b;rec(i+1)}}rec(0)
}}
console.log({profiles,feasible,flows,connChecks,nonConn});