"use strict";
function check(A,B,cutmark){
 const n=A.n+B.n,edge=(a,b)=>Math.min(a,b)*n+Math.max(a,b),edges=(P,k=0)=>P.slice(1).map((x,i)=>edge(x+k,P[i]+k));
 const cut=A.port.map((x,i)=>edge(x,B.port[i]+A.n));
 const red=[...edges(A.red),...edges(B.red,A.n),...cut.slice(0,2)];
 const blue=[...edges(A.blue),...edges(B.blue,A.n),...cut.slice(2)];
 const E=new Set([...red,...blue]),adj=Array.from({length:n},()=>[]);
 if(E.size!==2*n)throw Error('not simple quartic');
 for(const e of E){let x=e/n|0,y=e%n;adj[x].push(y);adj[y].push(x);}
 if(adj.some(x=>x.length!==4))throw Error('not quartic');
 const M=[...A.marks.map(x=>edge(...x)),...B.marks.map(x=>edge(x[0]+A.n,x[1]+A.n)),...(cutmark?[cut[0]]:[])];
 if(new Set(M.flatMap(e=>[e/n|0,e%n])).size!==6)throw Error('not matching markers');
 let sig={},total=0,hasR=false,hasB=false,markedDecomp={};
 function dfs(P,S){const u=P.at(-1);if(P.length===n){
  if(P[1]>u||!adj[u].includes(0))return;
  const E=[...edges(P),edge(u,0)];total++;hasR||=red.every(e=>E.includes(e));hasB||=blue.every(e=>E.includes(e));
  if(M.every(e=>E.includes(e))){let key=cut.map((d,i)=>E.includes(d)?'abcd'[i]:'').join('');sig[key]=(sig[key]??0)+1; const C=adj.map((L,v)=>L.filter(u=>!E.includes(edge(u,v)))); let r=0,q=-1,k=0;do{let t=C[r].find(u=>u!==q);q=r;r=t;k++;}while(r!==0);if(k===n)markedDecomp[key]=(markedDecomp[key]??0)+1;}
  return;
 }for(const v of adj[u])if(!(S>>v&1))dfs([...P,v],S|1<<v);}
 dfs([0],1);
 if(!hasR||!hasB||sig.ab!==1||sig.abcd)throw Error('unexpected decomposition/signatures');
 return {n,total,sig,markedDecomp};
}
const U={n:5,port:[0,1,1,3],red:[0,2,3,4,1],blue:[1,2,4,0,3],marks:[[0,2]]};
const V={n:7,port:[0,1,0,6],red:[0,2,3,4,5,6,1],blue:[0,1,4,2,5,3,6],marks:[[2,3],[1,6]]}; const output=[check(V,U,false)];
function pc(x){
const n=x.n,V=Array.from({length:n-1},(_,i)=>i+1),E=(a,b)=>n*Math.min(a,b)+Math.max(a,b),es=P=>P.slice(1).map((y,i)=>E(P[i],y)),ee=[...es(x.red.slice(1)),...es(x.Q.slice(1))],mark=x.marks.map(z=>E(...z)),u=x.red[1],w=x.Q[1],b=x.pt[1],d=x.pt[3];
function f(a,b,c,d){
if(a===b||c===d)return 0;
let k=0;function dfs(P,L){if(L.length){for(const y of L)if(ee.includes(E(P.at(-1),y)))dfs([...P,y],L.filter(z=>z!==y));return;}
if(!ee.includes(E(P.at(-1),b)))return;let F=new Set(es([...P,b]));if(!mark.every(x=>F.has(x)))return;
let Q=new Set(ee.filter(x=>!F.has(x)));let a=c,pr=-1,count=0;while(a!==d&&count<n){let t=V.find(t=>t!==pr&&Q.has(E(a,t)));if(t===undefined)break;pr=a;a=t;count++;}if(a===d&&count===n-2)k++;
}dfs([a],V.filter(x=>x!==a&&x!==b));return k;}
const ps=[[u,b,w,d],[u,w,b,d],[u,d,b,w]];return ps.map(([a,b,c,d])=>[f(a,b,c,d),f(c,d,a,b)]);}
const split=pc({n:V.n,pt:V.port,red:V.red,Q:V.blue,marks:V.marks});
if(JSON.stringify(split)!=='[[1,0],[1,0],[0,0]]')throw Error('local split count');
if(JSON.stringify(output)!=='[{"n":12,"total":84,"sig":{"ab":1,"cd":3,"ad":1},"markedDecomp":{"ab":1}}]')throw Error('global count');
console.log(JSON.stringify({split,output},null,2));
