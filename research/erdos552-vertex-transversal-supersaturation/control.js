// Run with Node.js.
const must=(ok,label)=>{if(!ok)throw Error(label)};
const ids=n=>Array.from({length:n},(_,i)=>i), sum=a=>a.reduce((x,y)=>x+y,0);
const result={graphs:0,vertices:0,signedIdentities:0,coverVertices:0,pencilControls:0,
  thresholdControls:0,offLineControls:0,certifiedDisjointCycles:0};
function ambient(q,poly){
 function mul(a,b){
   let c=0;for(;b;b>>=1){if(b&1)c^=a;a<<=1;if(a&q)a^=poly}
   return c;
 }
 const pts=[];
 for(let x=0;x<q;x++)for(let y=0;y<q;y++)pts.push([1,x,y]);
 for(let x=0;x<q;x++)pts.push([0,1,x]);
 pts.push([0,0,1]);
 const pol=pts.map(a=>Uint8Array.from(pts,b=>(mul(a[0],b[0])^mul(a[1],b[1])^mul(a[2],b[2]))===0));
 const nuc=pts.findIndex(a=>a.every(x=>x===1));
 const abs=ids(pts.length).filter(v=>pol[v][v]);
 return {pol,nuc,abs};
}
function degrees(q,g){
 const n=g.length,V=ids(n),adj=g.map(row=>V.filter(v=>row[v])),d=adj.map(r=>r.length);
 const z=d.map(x=>q+1-x), W=V.filter(v=>z[v]===0), L=V.filter(v=>z[v]>0), R=V.filter(v=>z[v]<0);
 const cov=V.map(()=>new Uint16Array(n));
 for(const row of adj)for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++)cov[row[i]][row[j]]++;
 const eps=V.map(()=>0),holes=V.map(()=>0);
 let twice=0,frob=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const k=cov[i][j];twice+=k*(k-1)/2;
   const ex=Math.max(0,k-1);eps[i]+=ex;eps[j]+=ex;frob+=2*ex*ex;
   if(!k){holes[i]++;holes[j]++;}
 }
 const Q=twice/2,P=-sum(R.map(v=>z[v])),delta=sum(z), az=adj.map(row=>sum(row.map(v=>z[v])));
 for(const v of V){
   must(holes[v]===q*z[v]+az[v]-2+eps[v],"row identity");
   if(z[v]===0)must(az[v]>=3-eps[v]-Number(eps[v]>0),"full vertex");
   if(z[v]<0)must(az[v]>=-q*z[v]+2-eps[v],"surplus vertex");
 }
 must(delta===3*q-3,"edge count");
 must(frob<=8*Q&&sum(eps)<=4*Q,"excess moment");
 must(sum(z.map(x=>x*x))+sum(holes)===(2*q+1)*delta-2*n+sum(eps),"signed sum");
 const loss=sum(L.map(v=>z[v]*(z[v]-1)))+
    sum(L.map(v=>z[v]*adj[v].filter(w=>z[w]>0).length))-
    sum(R.map(v=>z[v]*adj[v].filter(w=>z[w]<=0).length));
 must(loss===q*(delta+P)-sum([...W,...R].map(v=>az[v])),"column identity");
 must(loss<=q*delta-3*W.length-2*R.length+8*Q,"loss bound");
 result.graphs++;result.vertices+=n;result.signedIdentities+=n;
 return {adj,Q};
}
for(const [q,poly] of [[8,11],[16,19],[32,37],[64,67]]){
 const {pol,nuc,abs}=ambient(q,poly), universe=ids(pol.length);
 const missing=new Set(abs.slice(0,2)), retained=universe.filter(u=>!missing.has(u));
 const g=retained.map((u,i)=>Uint8Array.from(retained,(v,j)=>i!==j&&pol[u][v]));
 const local=new Map(retained.map((u,i)=>[u,i])), c=local.get(nuc);
 const b=local.get(universe.find(v=>v!==nuc&&!pol[v][v]&&abs.slice(2).some(a=>pol[a][v])));
 g[c][b]=g[b][c]=1;
 const {adj,Q}=degrees(q,g);must(Q===q-2,"sharp count");
 const extra=ids(retained.length).find(v=>v!==b&&v!==c);
 for(const cover of [[c],[b],[c,b],[c,extra],[b,extra]]){
   const S=new Set(cover),old=ids(retained.length).filter(v=>!S.has(v));
   const clean=old.filter(v=>old.filter(w=>g[v][w]).length===q+1);
   for(const v of S){
     const lines=adj[v].filter(u=>!S.has(u)&&u!==c);
     const indexes=ids(lines.length), graph=indexes.map(()=>new Uint8Array(lines.length));
     const outside=Math.max(...lines.map(u=>q+1-clean.filter(w=>pol[retained[u]][retained[w]]).length));
     let bad=0;
     for(const i of indexes)for(const j of indexes)if(i<j){
       const conflict=clean.some(w=>pol[retained[lines[i]]][retained[w]]&&pol[retained[lines[j]]][retained[w]]);
       if(conflict){graph[i][j]=graph[j][i]=1;bad++;}
     }
     must(bad<=Q,"bad pair injection");
     let open=indexes.slice(), independent=[];
     while(open.length){
       const u=open.reduce((best,w)=>sum(open.map(j=>graph[w][j]))<sum(open.map(j=>graph[best][j]))?w:best);
       independent.push(u);open=open.filter(w=>w!==u&&!graph[u][w]);
     }
     const centre=retained[v], correct=indexes.filter(i=>pol[centre][retained[lines[i]]]);
     if(independent.length-1>outside*(outside-1)){
       must(independent.every(i=>pol[centre][retained[lines[i]]]),"recovered centre");
       result.thresholdControls++;
     }
     const on=indexes.filter(i=>correct.includes(i)), off=indexes.filter(i=>!correct.includes(i));
     for(const i of off){
       const byClean=on.filter(j=>graph[i][j]).length;
       must(byClean>=on.length-outside,"off-pencil charge");result.offLineControls++;
     }
     result.pencilControls++;result.coverVertices++;
   }
 }
 const newNeighbors=abs.slice(0,q).map(a=>universe.find(v=>v!==nuc&&!pol[v][v]&&pol[a][v]));
 const oldOnly=retained.filter(v=>v!==nuc), picked=new Set(), disjoint=[];
 const edge=(a,b)=>Math.min(a,b)+","+Math.max(a,b);
 for(let i=0;i<q;i+=2){
   const [u,v]=newNeighbors.slice(i,i+2), w=oldOnly.find(w=>pol[u][w]&&pol[v][w]);
   must(w!==undefined&&w!==u&&w!==v,"paired common neighbour");
   const edges=[edge(nuc,u),edge(nuc,v),edge(u,w),edge(v,w)];
   if(edges.some(e=>picked.has(e)))continue;
   edges.forEach(e=>picked.add(e));disjoint.push(edges);
 }
 must(disjoint.length>=q/4,"large edge transversal fixture");
 result.certifiedDisjointCycles+=disjoint.length;
}
console.log(JSON.stringify(result));
