"use strict";
const X={n:5,port:[0,1,0,3],red:[0,2,3,4,1],blue:[0,4,2,1,3],marks:[[1,4]]};
const Y={n:6,port:[1,0,4,0],red:[0,2,3,4,5,1],blue:[0,1,3,5,2,4],marks:[[2,3]]};
const Z={n:6,port:[0,1,0,2],red:[0,2,3,4,5,1],blue:[0,4,1,3,5,2],marks:[[0,2],[1,5]]};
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
 let sig={},total=0,hasR=false,hasB=false;
 function dfs(P,S){const u=P.at(-1);if(P.length===n){
  if(P[1]>u||!adj[u].includes(0))return;
  const E=[...edges(P),edge(u,0)];total++;hasR||=red.every(e=>E.includes(e));hasB||=blue.every(e=>E.includes(e));
  if(M.every(e=>E.includes(e))){let key=cut.map((d,i)=>E.includes(d)?'abcd'[i]:'').join('');sig[key]=(sig[key]??0)+1;}
  return;
 }for(const v of adj[u])if(!(S>>v&1))dfs([...P,v],S|1<<v);}
 dfs([0],1);
 if(!hasR||!hasB||sig.ab!==1||sig.abcd)throw Error('unexpected decomposition/signatures');
 return {n,total,sig};
}
const U={n:5,port:[0,1,1,3],red:[0,2,3,4,1],blue:[1,2,4,0,3],marks:[[0,2]]};
const W={n:5,port:[0,1,3,0],red:[0,2,3,4,1],blue:[3,1,2,4,0],marks:[[1,4]]};
const output=[check(Z,U,false),check(Z,W,false)];

if(JSON.stringify(output)!=='[{"n":11,"total":64,"sig":{"ab":1,"bd":3}},{"n":11,"total":68,"sig":{"ab":1,"bc":1,"bd":1}}]')throw Error('fixture mismatch');
console.log(JSON.stringify(output,null,2));

