"use strict";
const perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[x,...t])):[[]],edge=(a,b)=>[Math.min(a,b),Math.max(a,b)],cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i]; return 0;};
function kernel(n,E){
 const adj=Array.from({length:n},()=>[]); for(const [a,b] of E){adj[a].push(b);adj[b].push(a);}
 const hubs=adj.map((v,i)=>v.length>2?i:-1).filter(x=>x>=0);
 if(!hubs.length)return JSON.stringify(["cycle",n]);
 const seg=[],used=new Set();
 for(const a of hubs)for(const b of adj[a]){
  if(used.has(edge(a,b).join()))continue;let u=a,v=b,k=1;used.add(edge(u,v).join());
  while(adj[v].length===2){[u,v]=[v,adj[v].find(x=>x!==u)];used.add(edge(u,v).join());k++;}
  if(a===v)return false;
  seg.push([a,v,k]);
 }
 let best=null;
 for(const p of perms(hubs)){
  const arr=seg.map(([u,v,k])=>[...edge(p.indexOf(u),p.indexOf(v)),k]).sort(cmp), cnt=[];
  for(const a of arr){if(cnt.length&&a.every((x,i)=>x===cnt.at(-1)[i]))cnt.at(-1)[3]++;else cnt.push([...a,1]);}
  const k=JSON.stringify([hubs.length,cnt]);if(best===null||k<best)best=k;
 }
 return best;
}
const E=[[0,1],[2,3],[0,4],[4,2],[0,5],[5,3],[1,6],[6,2],[1,7],[7,3]];
let counts={},blocks=new Map();let P=[],total=0,loop=0,proper=0;
function tar(n,F){
 let A=Array.from({length:n},()=>[]);F.forEach(([u,v],i)=>{A[u].push([v,i]);A[v].push([u,i]);});
 let D=Array(n).fill(-1),L=Array(n),S=[],t=0,out=[];
 function dfs(u,e0){D[u]=L[u]=t++;for(const [v,e] of A[u])if(e!==e0){
  if(D[v]<0){S.push(e);dfs(v,e);L[u]=Math.min(L[u],L[v]);if(L[v]>=D[u]){let b=[],p;do{p=S.pop();b.push(F[p]);}while(p!==e);out.push(b);}}
  else if(D[v]<D[u]){S.push(e);L[u]=Math.min(L[u],D[v]);}
 }}
 dfs(0,-1);if(S.length||D.includes(-1))throw Error('Tarjan connectivity');
 return out.map(B=>{const V=[...new Set(B.flat())];return [V.length,B.map(([x,y])=>[V.indexOf(x),V.indexOf(y)])];});
}

function bicon(Q,F){
 if(Q<=2)return true;
 const A=Array.from({length:Q},()=>[]);for(let [u,v] of F){A[u].push(v);A[v].push(u);}
 for(let j=0;j<Q;j++){let s=(j+1)%Q,stack=[s],S=new Set([s,j]);while(stack.length)for(let v of A[stack.pop()])if(!S.has(v))S.add(v),stack.push(v);if(S.size!==Q)return false;}
 return true;
}
function rec(n){
 if(P.length<8){for(let i=0;i<=n;i++){P.push(i);rec(Math.max(i+1,n));P.pop();}return;}
 total++; if(n===8)return;
 const M=new Map();for(let [i,j] of E){let [x,y]=[P[i],P[j]].sort((a,b)=>a-b);if(x===y){loop++;return;}M.set([x,y].join(),[x,y]);}
 proper++;let F=[...M.values()],b=bicon(n,F);
 for(let [v,B] of tar(n,F)){const kk=B.length+" "+v+" "+kernel(v,B);blocks.set(kk,(blocks.get(kk)||0)+1);}
 let s=F.length+" "+n+" "+(b?kernel(n,F):'articulate');counts[s]=(counts[s]||0)+1;
}
rec(0);const got=[...blocks].sort().map(([k,v])=>k+" "+v).join("\n");
const expected="1 2 [\"cycle\",2] 108\n10 6 [6,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[0,4,1,1],[1,2,1,1],[1,5,1,1],[2,5,1,1],[3,4,1,1],[3,5,1,1],[4,5,1,1]]] 1\n10 7 [5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[0,4,1,1],[1,2,1,1],[1,3,2,1],[2,4,2,1],[3,4,1,1]]] 2\n3 3 [\"cycle\",3] 76\n5 4 [2,[[0,1,1,1],[0,1,2,2]]] 126\n6 4 [4,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,1,1],[2,3,1,1]]] 44\n6 5 [2,[[0,1,1,1],[0,1,2,1],[0,1,3,1]]] 8\n7 5 [2,[[0,1,1,1],[0,1,2,3]]] 2\n7 5 [3,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[0,2,2,1],[1,2,1,1]]] 112\n7 5 [4,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,1,1],[2,3,2,1]]] 20\n7 6 [2,[[0,1,1,1],[0,1,2,1],[0,1,4,1]]] 4\n8 5 [4,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,1,1],[2,3,1,1]]] 8\n8 5 [5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[0,4,1,1],[1,2,1,1],[1,3,1,1],[2,4,1,1],[3,4,1,1]]] 8\n8 6 [2,[[0,1,1,1],[0,1,2,2],[0,1,3,1]]] 8\n8 6 [3,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[0,2,2,1],[1,2,2,1]]] 32\n8 6 [4,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[1,3,1,1],[2,3,1,1],[2,3,2,1]]] 4\n8 6 [4,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,1,1],[2,3,3,1]]] 10\n8 6 [4,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,2,1],[2,3,2,1]]] 4\n9 6 [4,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[0,2,2,1],[0,3,1,1],[1,3,1,1],[2,3,1,1]]] 4\n9 6 [4,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,2,1],[2,3,1,1]]] 8\n9 7 [3,[[0,1,1,1],[0,1,2,1],[0,2,1,1],[1,2,2,1],[1,2,3,1]]] 8\n9 7 [4,[[0,1,1,1],[0,2,1,1],[0,3,2,1],[1,2,1,1],[1,3,2,1],[2,3,2,1]]] 4";
if(total!==4140||loop!==3667||proper!==472||blocks.size!==22||got!==expected)throw Error("quotient block census");
console.log(JSON.stringify({total,loop,proper,blocks:blocks.size}));console.log(got);