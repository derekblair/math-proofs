const assert=require("node:assert/strict"),V=Array.from({length:8},(_,i)=>i),roles=[0,1,2,3,4],
  P=roles.flatMap(i=>roles.filter(j=>j>i).map(j=>[i,j])),pairIndex=new Map(P.map((p,i)=>[p.join(),i]));
let fixtures=0,comparisons=0,nonzero=0,buckets=0,emptyNeighborhoods=0,numericZeros=0,differentRootChoices=new Set();
for(let seed=1;seed<=48;seed++){
 let x=seed;const R=()=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x>>>24;};
 const G=V.map(()=>V.map(()=>false));for(const a of V)for(const b of V)if(a<b)G[a][b]=G[b][a]=(seed%6===0||R()%4!==0);
 const E=V.flatMap(a=>V.filter(b=>b>a&&G[a][b]).map(b=>[a,b])),N=V.map(a=>V.filter(b=>G[a][b])),d=N.map(v=>v.length),L=V.map(()=>[]);
 // Enumerate each structural triangle by smallest (degree,label).
 const K=[...V].sort((a,b)=>d[a]-d[b]||a-b),rank=V.map(a=>K.indexOf(a));let T=0;
 for(const a of K){const U=N[a].filter(b=>rank[b]>rank[a]);for(const b of U)for(const c of U)if(rank[b]<rank[c]&&G[b][c]){
   T++;L[a].push([b,c]);L[b].push([a,c]);L[c].push([a,b]);}}
 assert.equal(L.reduce((z,e)=>z+e.length,0),3*T);
 for(const a of V){
  const want=E.filter(([b,c])=>G[a][b]&&G[a][c]).map(p=>p.join()).sort();
  assert.deepEqual(L[a].map(p=>p.slice().sort((x,y)=>x-y).join()).sort(),want);
  if(!L[a].length)emptyNeighborhoods++;
 }
 const W=P.map(()=>V.map(()=>V.map(()=>R()%5-2))),u=roles.map(()=>V.map(()=>R()%5-2));
 const f=(i,j,a,b)=>i<j?W[pairIndex.get([i,j].join())][a][b]:W[pairIndex.get([j,i].join())][b][a];
 for(const D of [roles.map(()=>V),roles.map(i=>V.filter(a=>a!==((i+seed)%V.length)))]){
  const z=[];let ref=0;fixtures++;
  function brute(i){if(i===5){const q=u.reduce((w,v,r)=>w*v[z[r]],1)*P.reduce((w,[j,k])=>w*f(j,k,z[j],z[k]),1);
     ref+=q;if(!q)numericZeros++;return;}
   for(const a of D[i])if(z.slice(0,i).every(b=>G[a][b])){z[i]=a;brute(i+1);}}
  brute(0);if(ref)nonzero++;
  for(const arole of roles){
   const [j,k,l,t]=roles.filter(i=>i!==arole);
   let s=0;
   const rootBins=new Map();for(const a of D[arole])if(L[a].length){
     const k=Math.floor(Math.log2(d[a]))+","+Math.floor(Math.log2(L[a].length));
     if(!rootBins.has(k))rootBins.set(k,[]);rootBins.get(k).push(a);}
   buckets+=rootBins.size;
   for(const B of rootBins.values())for(const a of B){
    const dom=i=>D[i].filter(x=>G[a][x]),un=(i,x)=>u[i][x]*f(arole,i,a,x);
    const meta=L[a].flatMap(([x,y])=>[[x,y],[y,x]]).filter(([x,y])=>D[j].includes(x)&&D[k].includes(y));
    for(const [x,y] of meta)for(const v of dom(l))for(const w of dom(t))if(G[x][v]&&G[x][w]&&G[y][v]&&G[y][w]&&G[v][w]){
     const c0=u[arole][a]*un(j,x)*un(k,y)*f(j,k,x,y);
     const c1=un(l,v)*f(j,l,x,v)*f(k,l,y,v),c2=un(t,w)*f(j,t,x,w)*f(k,t,y,w);
     s+=c0*c1*c2*f(l,t,v,w);
    }
   }
   assert.equal(s+0,ref+0);comparisons++;
   if(s)differentRootChoices.add(arole);
  }
 }
}
assert(nonzero&&numericZeros&&differentRootChoices.size===5);
console.log(JSON.stringify({fixtures,comparisons,nonzero,buckets,emptyNeighborhoods,numericZeros,differentRootChoices:differentRootChoices.size}));
