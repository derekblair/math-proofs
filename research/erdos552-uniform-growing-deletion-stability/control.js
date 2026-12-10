// Run with Node.js.
const result = (function () {

const check=(ok,label)=>{if(!ok)throw Error(label)};
const sum=a=>a.reduce((s,x)=>s+x,0);
const range=n=>Array.from({length:n},(_,i)=>i);
const count={graphs:0,vertices:0,positiveSurplusGraphs:0,deficitThreeGraphs:0,parameters:0,subplaneChecks:0,highRemovalRows:0,fiberNeighborRows:0,thresholdChecks:0,activeAssignments:0,geometricEqualityFixtures:0,geometricBelowFixtures:0,geometricDeletionFixtures:0};
function sample(q,poly){
 function mul(a,b){
  let c=0;
  for(;b;b>>=1){if(b&1)c^=a;a<<=1;if(a&q)a^=poly}
  return c;
 }
 const points=[];
 for(const x of range(q))for(const y of range(q))points.push([1,x,y]);
 for(const x of range(q))points.push([0,1,x]);
 points.push([0,0,1]);
 const edges=points.map(p=>points.map((z,j)=>p!==points[j]&&(mul(p[0],z[0])^mul(p[1],z[1])^mul(p[2],z[2]))===0));
 const abs=points.map((p,i)=>(p[0]^p[1]^p[2])===0?i:-1).filter(v=>v>=0);
 const non=range(points.length).filter(v=>!abs.includes(v));

 for(const p of [2,4]){
  if(p>=q||Math.log2(q)%Math.log2(p))continue;
  const fixed=x=>{let z=x;for(let t=1;t<p;t++)z=mul(z,x);return z===x;};
  const I=range(points.length).filter(i=>points[i].every(fixed));
  const e=sum(I.map(i=>I.filter(j=>edges[i][j]).length))/2;
  check(I.length===p*p+p+1&&e-I.filter(i=>!abs.includes(i)).length===(p**3+p)/2,"subplane deletion score");
  count.subplaneChecks++;
 }
 const norm=edges[abs[0]].findIndex((v,i)=>v&&non.includes(i));
 const x=abs[0], line=non.filter(v=>edges[x][v]);
 const first=line.find(v=>line.some(w=>w!==v&&!edges[v][w]));
 const second=line.find(w=>w!==first&&!edges[first][w]);
 return {edges,deletions:[[abs[0],norm],[abs[0],abs[1]],[non[0],non[1]],[abs.at(-1),non.at(-1)],[first,second]]};
}
function verify(a,q,deleted=2){
 const V=range(a.length), n=V.length, d=a.map(row=>row.filter(Boolean).length), z=d.map(x=>q+1-x);
 const R=V.filter(v=>z[v]<0), W=V.filter(v=>z[v]===0), L=V.filter(v=>z[v]>0);
 const p=R.length,b=L.length,h=W.length, P=-sum(R.map(v=>z[v])),D=sum(z),Q=D+P,sigma=Q-b;
 const az=V.map(v=>sum(V.filter(w=>a[v][w]).map(w=>z[w])));
 const r=V.map(v=>L.filter(w=>a[v][w]).length);
 const holes=V.map(()=>0), sole=V.map(()=>-1);
 let uLL=0,uLR=0,uLW=0,uWW=0,uWR=0;
 const covered=V.map(()=>new Uint8Array(n));
 for(const vertex of V){
  const neighbors=V.filter(u=>a[vertex][u]);
  for(let i=0;i<neighbors.length;i++)for(let j=i+1;j<neighbors.length;j++){
   const x=neighbors[i],y=neighbors[j];
   check(covered[x][y]===0,"C4");
   covered[x][y]=1;
  }
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if(covered[i][j])continue;
  holes[i]++;holes[j]++;sole[i]=j;sole[j]=i;
  const si=Math.sign(z[i]),sj=Math.sign(z[j]);
  if(si===1&&sj===1)uLL++;
  if(si*sj===-1)uLR++;
  if(si+sj===1)uLW++;
  if(si===0&&sj===0)uWW++;
  if(si+sj===-1)uWR++;
 }
 for(const v of V)check(holes[v]===q*z[v]+az[v]-deleted,"local codegree");
 const eta=sum(W.map(v=>az[v]-deleted-1)),rho=sum(R.map(v=>holes[v]));
 const chi=sum(L.map(v=>z[v]*(z[v]-1)));
 const loss=chi+sum(L.map(v=>z[v]*r[v]))-sum(R.map(v=>z[v]*(d[v]-r[v])));
 const tau=deleted+1,c=D-tau*q;
 check(loss+eta+rho===(c+deleted*tau)*q+tau*(c+deleted-1+P-sigma)+p,"signed budget");
 check(2*uLL+uLW+uLR===q*Q+sum(L.map(v=>az[v]))-deleted*b,"low defect sum");
 check(2*uWW+uLW+uWR===h+eta,"full defect sum");
 check(sum(r.map(x=>x*x))===q*b-sigma+b*(b-1)-2*uLL,"raw moment");
 const w=V.map(v=>z[v]===0?r[v]-tau:z[v]>0?r[v]:r[v]-1+z[v]);
 for(const v of V)check(W.filter(x=>a[v][x]).length<=q-w[v],"deletion weight");



 for(const x of R){
  const weight=r[x]-1+z[x];
  const remainingFull=W.filter(w=>!a[x][w]).length;
  check(weight>=q-sigma,"high-surplus weight");
  check(remainingFull>=q*q-deleted*q+1-deleted-c-P-p,"high-surplus full set");
  count.highRemovalRows++;
 }
 const activeTight=W.filter(v=>holes[v]===1&&z[sole[v]]>0&&!R.some(j=>a[v][j]));
 const actSet=new Set(activeTight.map(v=>sole[v])), active=[...actSet];
 const tightSet=new Set(activeTight);
 count.activeAssignments+=activeTight.length;
 check(active.length*q>=activeTight.length,"active capacity");
 for(const v of activeTight)check(active.filter(x=>a[v][x]).every(x=>x===sole[v]),"unique active neighbor");


 const fiberSizes=new Map(active.map(x=>[x,activeTight.filter(v=>sole[v]===x).length]));
 for(const v of W){
  if(tightSet.has(v))continue;
  for(const x of active.filter(w=>a[v][w])){
   const hasCommon=covered[Math.min(v,x)][Math.max(v,x)]===1;
   if(hasCommon)check(fiberSizes.get(x)<=holes[v],"rich neighbor must be uncovered");
   count.fiberNeighborRows++;
  }
 }
 for (const h of [1,2,3,4,5]){
  const rich=active.filter(x=>fiberSizes.get(x)>=h);
  const countRichNeighbors=v=>rich.filter(x=>a[v][x]).length;
  const smallRows=W.filter(v=>!tightSet.has(v)&&holes[v]<h);
  check(smallRows.every(v=>countRichNeighbors(v)<=holes[v]),"small row cap");
  count.thresholdChecks++;
 }
 count.graphs++;count.vertices+=n;
 if(R.length)count.positiveSurplusGraphs++;
 if(L.some(v=>z[v]>=3))count.deficitThreeGraphs++;
}
for(const [q,poly] of [[4,7],[8,11],[16,19],[32,37]]){
 const {edges,deletions}=sample(q,poly);
 for(let deleted=3;deleted<=12;deleted++){
  const keep=range(edges.length).filter(i=>i>=deleted);
  verify(keep.map(v=>keep.map(w=>edges[v][w])),q,deleted);
 }
 for(const [i,j] of deletions){
  const V=range(edges.length).filter(v=>v!==i&&v!==j);
  const adj=V.map(v=>V.map(w=>edges[v][w]));

  const ambientDegree=v=>edges[v].filter(Boolean).length;
  const m=sum(adj.map(row=>row.filter(Boolean).length))/2, baseline=q*(q+1)**2/2-2*q;
  const absoluteCount=Number(ambientDegree(i)===q)+Number(ambientDegree(j)===q);
  const expectEquality=absoluteCount===2||(absoluteCount===1&&edges[i][j]);
  check((m===baseline)===expectEquality&&m<=baseline,"exact geometry deletion type");
  if(m===baseline)count.geometricEqualityFixtures++;else count.geometricBelowFixtures++;
  count.geometricDeletionFixtures++;
  verify(adj,q);
  if(q<=16){
   const n=adj.length,degree=adj.map(row=>row.filter(Boolean).length), hi=range(n).filter(v=>degree[v]===q+1);
   if(hi.length>=2){
    const x=hi[0],y=hi.find(v=>v!==x&&!adj[x][v]);
    if(y!==undefined){
     const modified=adj.map(row=>row.slice());
     for(let u=0;u<n;u++)if(adj[x][u])for(let v=0;v<n;v++)if(adj[u][v]&&adj[v][y])modified[u][v]=modified[v][u]=false;
     modified[x][y]=modified[y][x]=true;
     verify(modified,q);
    }
   }
   const thinner=adj.map(row=>row.slice()), v=V.length>>1;
   for(const u of range(n).filter(u=>adj[u][v]).slice(0,4))thinner[u][v]=thinner[v][u]=false;
   verify(thinner,q);
  }
 }
}

for(let s=1n;s<=16n;s++)for(let t=0n;t<=200n;t++){
 const K=s+t,D=K*K,A0=2n*(K+1n),B0=A0*(t+1n),Y0=2n*B0,mu=K*K;
 const C1=s+Y0+(K-1n)*(mu-1n),a0=s+Y0+(K-1n)*(t>0n?t-1n:0n);
 const beta=(s-1n)*(s-2n)/2n-t;
 const Cst=beta*beta+(2n*s-3n)*beta-(s-1n)**2n*(s-2n);
 const bounds=[s**4n+2n*s**3n+1n,Cst<0n?-Cst:Cst,A0*(B0+1n)*B0/2n*(D>2n?D:2n),
   2n*(2n*(s+2n+Y0)+K*K+(2n*K-1n)*(mu-1n)+1n),
   2n*(K+1n)*(s+1n+Y0)+K*(K+1n)*(mu-1n),s+Y0,a0,beta+(t+1n)*(K-1n),
   2n*(K+1n)*(C1+1n),2n*K,K+Y0*(Y0-1n),
   6n*a0**4n+9n*a0**3n+19n*a0*a0+8n*a0,(s+t+2n)**2n];
 check(bounds.every(b=>b<1000000n*(K+1n)**8n),"completion threshold");
 count.parameters++;
}

return count;

})();
console.log(JSON.stringify(result));
