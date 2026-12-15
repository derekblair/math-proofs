"use strict";
const K={n:4,P:[0,2,3,1],Q:[2,1,0,3],m:[0,2]}, L={n:5,P:[0,2,3,4,1],Q:[2,4,0,1,3],m:[1,4]};
const swap=A=>{const f=x=>x===2?3:x===3?2:x;return {...A,P:A.P.map(f),Q:A.Q.map(f),m:A.m.map(f)};};
const result=[];
for(const [X,Y] of [[K,K],[K,swap(K)],[K,L]]){
 const N=X.n+Y.n,E=(a,b)=>Math.min(a,b)*N+Math.max(a,b),edges=(P,s=0)=>P.slice(1).map((v,i)=>E(P[i]+s,v+s)),C=[0,1,2,3].map(i=>E(i,X.n+i));
 const R=[...edges(X.P),...edges(Y.P,X.n),...C.slice(0,2)],B=[...edges(X.Q),...edges(Y.Q,X.n),...C.slice(2)];
 const M=[E(...X.m),E(...Y.m.map(x=>x+X.n)),C[1]],adj=Array.from({length:N},()=>[]);
 const ck=(p,m)=>{if(!p)throw Error(m);};
 ck(new Set([...R,...B]).size===2*N,'simple');
 for(const e of [...R,...B]){let u=e/N|0,v=e%N;adj[u].push(v);adj[v].push(u);}
 ck(adj.every(l=>l.length===4),'quartic');
 let sig={},H=0,foundR=false,foundB=false;
 function dfs(P,bits){const u=P.at(-1);if(P.length===N){if(!adj[u].includes(0)||P[1]>u)return;const es=[...edges(P),E(u,0)];H++;foundR||=R.every(e=>es.includes(e));foundB||=B.every(e=>es.includes(e));if(M.every(e=>es.includes(e))){let g=C.map((x,i)=>es.includes(x)?'abcd'[i]:'').join('');sig[g]=(sig[g]??0)+1;}return;}for(const v of adj[u])if(!(bits>>v&1))dfs([...P,v],bits|1<<v);}
 dfs([0],1);
 ck(foundR&&foundB&&sig.ab===1,'red/blue Hamilton, fixed marked unique');
 result.push({N,H,sig});
}
if(JSON.stringify(result.map(o=>o.sig))!==JSON.stringify([{ab:1,bd:4,bc:1},{ab:1,bd:2,bc:2,abcd:1},{ab:1,bd:2,abcd:1}]))throw Error(JSON.stringify(result));
console.log(JSON.stringify(result,null,2));