
const A = [[8,[[0,1],[1,2],[0,2],[0,3],[1,3],[2,4],[4,5],[5,6],[6,7],[3,7]]],[8,[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[2,5],[5,6],[6,7],[3,7]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[2,4],[1,5],[5,6],[6,7],[3,7]]],[8,[[0,1],[1,2],[0,2],[0,3],[3,4],[4,5],[1,5],[2,6],[6,7],[3,7]]],[8,[[0,1],[1,2],[0,2],[0,3],[3,4],[4,5],[1,5],[2,6],[6,7],[4,7]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[1,5],[2,6],[6,7],[4,7]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[1,5],[2,6],[6,7],[5,7]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[2,5],[1,6],[6,7],[3,7]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[2,5],[1,6],[6,7],[4,7]]],[7,[[0,1],[1,2],[0,2],[0,3],[1,3],[0,4],[2,4],[3,5],[5,6],[4,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[1,3],[2,4],[3,4],[0,5],[5,6],[4,6]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[5,6],[1,6],[2,7],[5,7]]],[8,[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[5,6],[2,6],[4,7],[6,7]]],[8,[[0,1],[1,2],[2,3],[3,4],[0,4],[0,5],[5,6],[2,6],[3,7],[5,7]]],[7,[[0,1],[1,2],[0,2],[0,3],[1,3],[0,4],[4,5],[2,5],[3,6],[4,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[1,3],[0,4],[4,5],[2,5],[3,6],[5,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[1,3],[2,4],[4,5],[3,5],[2,6],[5,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[0,5],[3,5],[2,6],[5,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[0,5],[4,5],[2,6],[3,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[2,5],[3,5],[1,6],[5,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[2,5],[3,5],[4,6],[5,6]]],[7,[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[3,5],[4,5],[2,6],[5,6]]],[7,[[0,1],[1,2],[2,3],[0,3],[0,4],[2,4],[1,5],[3,5],[0,6],[5,6]]],[7,[[0,1],[1,2],[2,3],[0,3],[0,4],[2,4],[1,5],[3,5],[4,6],[5,6]]]];
let seed=2817;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const N=4, U=Array.from({length:N},(_,x)=>x), sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0), prod=(xs,f)=>xs.reduce((s,x)=>s*f(x),1);
const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
let nz=0,total=0;
for(const [n,E] of A)for(let sample=0;sample<4;sample++){
 let W=Array.from({length:n},()=>Array(n).fill(null));const adj=W.map(()=>[]);
 for(const [a,b] of E){const M=U.map(i=>U.map(j=>i===j?0:((rnd()>>>8)%5)-2));W[a][b]=M;W[b][a]=U.map(i=>U.map(j=>M[j][i]));adj[a].push(b);adj[b].push(a);}
 const V=adj.map((_,i)=>i), hubs=V.filter(i=>adj[i].length>2), used=new Set(), lab=(a,b)=>Math.min(a,b)+","+Math.max(a,b);
 const mm=(X,Y)=>U.map(a=>U.map(b=>sum(U,x=>X[a][x]*Y[x][b])));
 let K=W.map(()=>Array(n).fill(null));
 for(const a of hubs)for(const b of adj[a]){
  if(used.has(lab(a,b)))continue;let u=a,v=b,M=W[a][b];used.add(lab(u,v));
  while(adj[v].length===2){const x=adj[v].find(y=>y!==u);M=mm(M,W[v][x]);[u,v]=[v,x];used.add(lab(u,v));}
  const P=K[a][v];if(P)M=U.map(i=>U.map(j=>M[i][j]*P[i][j]));
  K[a][v]=M;K[v][a]=U.map(i=>U.map(j=>M[j][i]));
 }
 if(used.size!==E.length)throw Error("uncovered edge");
 const factor=(a,b,x,y)=>K[a][b]?.[x][y]??1;
 function assignments(v,f,z={}){if(!v.length)return f(z); const [a,...t]=v;return sum(U,x=>assignments(t,f,{...z,[a]:x}));}
 const literal=assignments(V,x=>prod(E,([a,b])=>W[a][b][x[a]][x[b]]));
 let folded;
 if(hubs.length<=5){
  const pivot=hubs.find(a=>hubs.filter(b=>K[a][b]).length<=3), q=hubs.filter(b=>b!==pivot),piv2=q.length===4?q.find(b=>!K[pivot][b]):null;
  const bd=q.filter(b=>b!==piv2), spoke=(a,x)=>a===null?1:sum(U,y=>prod(bd,b=>factor(a,b,y,x[b])));
  folded=assignments(bd,x=>prod(pairs(bd),([a,b])=>factor(a,b,x[a],x[b]))*spoke(pivot,x)*spoke(piv2,x));
 }else{
  const X=hubs[0], sides=[X,...hubs.slice(1).filter(b=>!K[X][b])], oth=hubs.filter(b=>!sides.includes(b));
  if(sides.length===3&&oth.length===3&&pairs(sides).every(([a,b])=>!K[a][b])&&pairs(oth).every(([a,b])=>!K[a][b])){
   folded=assignments(sides,x=>prod(oth,b=>sum(U,y=>prod(sides,a=>factor(a,b,x[a],y)))));
  }else{
   let p=null; for(const a of hubs)for(const b of hubs)for(const c of hubs)if(a<b&&b<c&&K[a][b]&&K[a][c]&&K[b][c])p=[a,b,c];
   if(!p)throw Error("bad prism");
   let q=p.map(a=>hubs.find(b=>!p.includes(b)&&K[a][b]));
   folded=assignments(q,y=>prod(pairs(q),([a,b])=>factor(a,b,y[a],y[b]))*assignments(p,x=>prod(pairs(p),([a,b])=>factor(a,b,x[a],x[b]))*prod(p,(a)=>factor(a,q[p.indexOf(a)],x[a],y[q[p.indexOf(a)]]))));
  }
 }
 if(literal!==folded)throw Error([n,literal,folded]);total++;if(literal)nz++;
}
if(total!==96||nz!==96)throw Error([total,nz]);
if(639*25>=1999*8)throw Error("rational budget");
console.log({total,nz,hubs:A.reduce((o,[n,E])=>{let k=Array.from({length:n},(_,v)=>E.filter(x=>x.includes(v)).length>2).filter(Boolean).length;o[k]=(o[k]??0)+1;return o;},{})});
