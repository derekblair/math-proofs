"use strict";
let seed=0x76234abc;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function words(p){let n=p.length,W=[],a=[];function f(mask){if(a.length===n){W.push(a.slice());return}for(let i=0;i<n;i++)if(!(mask>>i&1)&&!(p[i]&~mask)){a.push(i);f(mask|1<<i);a.pop()}}f(0);return W}
function flow(A,B){let n=A.length,m=B.length,N=n+m+2,s=N-2,t=N-1,E=Array.from({length:N},()=>[]);function edge(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1])}
for(let i=0;i<n;i++)edge(s,i,m);for(let j=0;j<m;j++)edge(n+j,t,n);
const rank=w=>w.reduce((a,y,i)=>(a[y]=i,a),[]);let aa=A.map(rank),bb=B.map(rank);
for(let i=0;i<n;i++)for(let j=0;j<m;j++)if(aa[i].every((v,y)=>bb[j][y]<=v+1))edge(i,n+j,n*m);
let f=0;for(;;){let lev=new Int32Array(N).fill(-1),q=[s];lev[s]=0;for(let k=0;k<q.length;k++)for(let [v,c] of E[q[k]])if(c&&lev[v]<0){lev[v]=lev[q[k]]+1;q.push(v)}if(lev[t]<0)return f===n*m;
let it=new Int32Array(N);function dfs(u,c){if(u===t)return c;for(;it[u]<E[u].length;it[u]++){let e=E[u][it[u]],[v,cap,j]=e;if(cap&&lev[v]===lev[u]+1){let z=dfs(v,Math.min(c,cap));if(z){e[1]-=z;E[v][j][1]+=z;return z}}}return 0}let a;while((a=dfs(s,n*m)))f+=a;}}
let cases=0,nonconv=0,classes=0,logChecks=0,skip=0;
for(let tr=0;tr<6000;tr++){let n=4+rnd(5),p=Array(n).fill(0),den=8+rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];
let target=2+rnd(Math.min(4,n-2)-1),S=[];while(S.length<target){let x=rnd(n);if(!S.includes(x))S.push(x)}let Q=[...Array(n).keys()].filter(x=>!S.includes(x)),bad=Q.some(y=>S.some(x=>p[y]>>x&1)&&S.some(x=>p[x]>>y&1));
let G=new Map();for(let w of words(p)){let a=w.map((x,i)=>[x,i]).filter(([x])=>S.includes(x)),k=a[0][1],key=a.map(([x,i])=>x+":"+(i-k)).join(",");if(!G.has(key))G.set(key,Array.from({length:n},()=>[]));G.get(key)[k].push(w)}
for(let [key,W] of G){classes++;let nonempty=W.map((a,i)=>a.length?i:-1).filter(i=>i>=0);if(nonempty.at(-1)-nonempty[0]+1!==nonempty.length)throw Error("gap");
for(let i=1;i<n-1;i++)if(W[i-1].length&&W[i+1].length){logChecks++;if(W[i].length**2<W[i-1].length*W[i+1].length)throw Error("log concavity failure")}
for(let i=0;i<n-1;i++)if(W[i].length&&W[i+1].length){if(W[i].length*W[i+1].length>30000){skip++;continue}cases++;if(bad)nonconv++;if(!flow(W[i],W[i+1]))throw Error(JSON.stringify({p,S,key,i,A:W[i],B:W[i+1]}))}}
}
console.log({cases,nonconv,classes,logChecks,skip});