// Run with Node.js.
const assert = (condition, label) => { if (!condition) throw new Error(label); };
const range = n => Array.from({ length:n }, (_,i) => i);
let seed = 425631;
function random(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
function fieldHost(q, modulus) {
  function mul(a,b) {
    let c = 0;
    for (; b; b >>= 1) {
      if (b & 1) c ^= a;
      a <<= 1;
      if (a & q) a ^= modulus;
    }
    return c;
  }
  const pts = [];
  for (let x=0;x<q;x++) for (let y=0;y<q;y++) pts.push([1,x,y]);
  for (let x=0;x<q;x++) pts.push([0,1,x]);
  pts.push([0,0,1]);
  const polar = pts.map(a => Uint8Array.from(pts, b =>
    Number((mul(a[0],b[0]) ^ mul(a[1],b[1]) ^ mul(a[2],b[2])) === 0)));
  const nucleus = pts.findIndex(a => a[0] && a[0]===a[1] && a[0]===a[2]);
  return {polar,nucleus};
}
const stats={fixtures:0, vertices:0, individuallySafeEdges:0, falseNonedges:0,
  recoveredLines:0, restoredIncidences:0, retainedNuclei:0, deletedNuclei:0, extremalCases:0, sharpCases:0};
for (const [q,poly,fixtures] of [[8,11,14],[16,19,30],[32,37,12]]) {
  const {polar,nucleus} = fieldHost(q,poly);
  for (let t=0;t<fixtures;t++) {
    const r = q===8 || t<3 ? 2 : 2+random(q===16 ? 5 : 8);
    const abs = range(polar.length).filter(v=>polar[v][v]);
    const other = range(polar.length).find(v=>v!==nucleus&&!polar[v][v]&&polar[abs[0]][v]);
    const marked = [[abs[0],abs[1]],[abs[0],nucleus],[abs[0],other]];
    const removed = new Set(t<3 ? marked[t] : t%2 ? [nucleus] : []);
    while (removed.size<r) { const v=random(polar.length); if(t%2 || v!==nucleus)removed.add(v); }
    const old = range(polar.length).filter(v=>!removed.has(v));
    for(let i=old.length-1;i>0;i--){const j=random(i+1);[old[i],old[j]]=[old[j],old[i]];}
    const n=old.length,V=range(n);
    const g=old.map((v,i)=>Uint8Array.from(old,(u,j)=>i===j?0:polar[v][u]));
    const existingEdges=[];
    for(const u of V)for(const v of V)if(u<v&&g[u][v])existingEdges.push([u,v]);
    const missing=t<3?0:q===8?t%2:t%4;
    let minimumPaths=Infinity;
    for(let i=0;i<missing;i++){
      const j=random(existingEdges.length),[u,v]=existingEdges[j];
      g[u][v]=g[v][u]=0;
      existingEdges[j]=existingEdges.at(-1);existingEdges.pop();
    }
    const adj=g.map(row=>V.filter(v=>row[v]));
    for(const u of V){
      const walks = new Uint32Array(n);
      for(const a of adj[u])for(const b of adj[a])for(const v of adj[b])walks[v]++;
      for(let v=u+1;v<n;v++)if(!g[u][v]){
        const hostEdge=polar[old[u]][old[v]]===1;
        assert((walks[v]===0)===hostEdge,"edge saturation");
        if(hostEdge)stats.individuallySafeEdges++;
        else {
          assert(walks[v]>=q-2*r-2-missing,"path lower bound");
          stats.falseNonedges++;
          minimumPaths=Math.min(minimumPaths,walks[v]);
        }
      }
      // Saturation must use the original graph in every row.
      adj[u].safe=V.filter(v=>v>u&&!g[u][v]&&walks[v]===0);
    }
    if(t<3){
      assert(minimumPaths>=q-2,"sharp two-point lower bound");
      stats.extremalCases++;
      if(t===0){assert(minimumPaths===q-2,"sharp witness");stats.sharpCases++;}
    }
    for(const u of V)for(const v of adj[u].safe)g[u][v]=g[v][u]=1;
    const neighbors=g.map(row=>V.filter(v=>row[v]));
    const triangleFree=V.filter(v=>!neighbors[v].some(x=>neighbors[v].some(y=>g[x][y])));
    const inferredNucleus=triangleFree.find(v=>triangleFree.filter(u=>g[v][u]).length>1);
    assert(inferredNucleus=== (removed.has(nucleus)?undefined:old.indexOf(nucleus)),"nucleus");
    if(inferredNucleus===undefined)stats.deletedNuclei++;else stats.retainedNuclei++;
    const absolutes=new Set(triangleFree.filter(v=>v!==inferredNucleus));
    for(const v of V){
      assert(absolutes.has(v)===Boolean(polar[old[v]][old[v]]),"absolute loop");
      if(absolutes.has(v))g[v][v]=1;
    }
    const covered=V.map(()=>new Uint8Array(n));
    for(const line of V){
      const points=V.filter(v=>g[v][line]);
      for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){
        const u=points[i],v=points[j];
        assert(!covered[u][v],"old line multiplicity");
        covered[u][v]=covered[v][u]=1;
      }
    }
    const traces=new Map();
    for(const u of V){
      const closed=V.filter(v=>v===u||!covered[u][v]);
      if(closed.length<2||closed.some(v=>closed.some(w=>v!==w&&covered[v][w])))continue;
      traces.set(closed.join(","),closed);
    }
    assert(traces.size===r,"all missing line traces");
    const actualMissing=[...removed];
    const missingByTrace=new Map(actualMissing.map(a=>[
      V.filter(v=>polar[old[v]][a]).join(","),a
    ]));
    const order=[...traces.keys()].map(s=>missingByTrace.get(s));
    assert(order.every(v=>v!==undefined),"missing line identification");
    const supports=[...traces.values()].map(vertices=>new Set(vertices));
    const X=V.map(u=>supports.map(s=>Number(s.has(u))));
    for(let j=0;j<r;j++){
      const u=V.find(v=>X[v][j]&&X[v].filter(Boolean).length===1);
      assert(u!==undefined,"unit row");
      for(let k=0;k<r;k++){
        const value=1-V.reduce((sum,v)=>sum+g[u][v]*X[v][k],0);
        assert(value===polar[order[j]][order[k]],"new incidence");
        stats.restoredIncidences++;
      }
    }
    stats.fixtures++;stats.vertices+=n;stats.recoveredLines+=r;
  }
}
console.log(JSON.stringify(stats));
