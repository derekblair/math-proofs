"use strict"; const assert=require("node:assert/strict");
const N=14,all=(1<<N)-1,groups=[[0,1,2],[3,4],[5,6],[7,8],[9,10],[11,12,13]],phantom=[[3,7],[5,9],[4,8]],real=[0,1,2,6,10,11,12,13];
const bit=(x,i)=>(x>>i)&1,range=n=>Array.from({length:n},(_,i)=>i);
function perfectMatching(v){if(v.length===0)return [[]];let out=[];for(let i=1;i<v.length;i++)for(let m of perfectMatching(v.filter((_,j)=>j!==0&&j!==i)))out.push([[v[0],v[i]],...m]);return out}
function connected(v,es){if(!v.length)return true;let g=new Map(v.map(x=>[x,[]]));for(let[a,b]of es){if(!g.has(a)||!g.has(b))throw Error("degree index");g.get(a).push(b);g.get(b).push(a)}let seen=new Set(),st=[v[0]];while(st.length){let x=st.pop();if(seen.has(x))continue;seen.add(x);st.push(...g.get(x))}return seen.size===v.length}
function chosen(mask,es){return es.filter(([a,b])=>bit(mask,a)&&bit(mask,b))}
function lift(mask,q){
 // Independent approach: enumerate every selection of the five literal red path edges,
 // require degree two of each deleted vertex, and check the combined local/outside graph.
 let ps=range(14).filter(i=>bit(mask,i)),vm=ps.concat(range(6).map(i=>14+i));
 for(let flags=0;flags<32;flags++){
   let es=chosen(mask,q),deg=Array(6).fill(0);
   for(let i=0;i<6;i++)for(let p of groups[i])if(bit(mask,p)){deg[i]++;es.push([p,14+i])}
   for(let i=0;i<5;i++)if(bit(flags,i)){deg[i]++;deg[i+1]++;es.push([14+i,15+i])}
   if(deg.every(d=>d===2)&&connected(vm,es))return true;
 }
 return false;
}
function weight(mask,ec,fc,t){let base=bit(mask,t.edges[0][0]),w=bit(t.w,0);for(let i=1;i<7;i++)if(bit(t.w,i))w^=base^bit(mask,t.edges[i][0]);if(bit(t.w,7))w^=ec^base;if(bit(t.w,8))w^=fc^base;return w}
function coefficient(mask,ec,fc,q,ts){let s=0,P=range(14).filter(i=>bit(mask,i)),Q=range(14).filter(i=>!bit(mask,i));for(let t of ts){if(t.edges.some(([a,b])=>bit(mask,a)!==bit(mask,b)))continue;if(!weight(mask,ec,fc,t))continue;if(connected(P,chosen(mask,q).concat(chosen(mask,t.edges)))&&connected(Q,chosen(all^mask,q).concat(chosen(all^mask,t.edges))))s^=1}return s}

const scenarios=[{"shore":3,"templates":[{"edges":[[0,3],[1,4],[13,9],[11,10],[2,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[1,4],[11,9],[13,10],[2,12],[5,8],[6,7]],"w":256},{"edges":[[1,3],[2,4],[12,9],[13,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[12,9],[11,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[13,9],[11,10],[2,12],[5,8],[6,7]],"w":256},{"edges":[[1,3],[0,4],[11,9],[13,10],[2,12],[5,8],[6,7]],"w":256}]},{"shore":12291,"templates":[{"edges":[[0,3],[1,4],[12,9],[13,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[1,4],[11,9],[13,10],[2,12],[5,8],[6,7]],"w":160},{"edges":[[0,3],[1,4],[12,9],[11,10],[2,13],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[12,9],[13,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[13,9],[11,10],[0,12],[5,8],[6,7]],"w":256},{"edges":[[1,3],[2,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[12,9],[11,10],[0,13],[5,8],[6,7]],"w":256},{"edges":[[2,3],[0,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[13,9],[11,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":256},{"edges":[[2,3],[1,4],[11,9],[12,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[11,9],[13,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[11,9],[12,10],[2,13],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[13,9],[11,10],[2,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160}]},{"shore":5,"templates":[{"edges":[[0,3],[1,4],[13,9],[11,10],[2,12],[5,8],[6,7]],"w":160},{"edges":[[0,3],[1,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":256},{"edges":[[2,3],[0,4],[13,9],[11,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[2,3],[0,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[2,3],[0,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[13,9],[11,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":256},{"edges":[[2,3],[1,4],[13,9],[11,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160}]},{"shore":12293,"templates":[{"edges":[[0,3],[1,4],[12,9],[13,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[1,4],[13,9],[11,10],[2,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[1,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[1,4],[12,9],[11,10],[2,13],[5,8],[6,7]],"w":256},{"edges":[[1,3],[2,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[11,9],[12,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[11,9],[13,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[12,9],[13,10],[2,11],[5,8],[6,7]],"w":160}]},{"shore":1031,"templates":[{"edges":[[0,3],[1,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[12,9],[11,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[13,9],[11,10],[1,12],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[11,9],[12,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[13,9],[11,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[11,9],[13,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[12,9],[11,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[11,9],[12,10],[2,13],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[12,9],[13,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[11,9],[13,10],[2,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[12,9],[11,10],[2,13],[5,8],[6,7]],"w":160}]},{"shore":4103,"templates":[{"edges":[[0,3],[1,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[12,9],[13,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[12,9],[11,10],[0,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[13,9],[11,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[2,3],[0,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[2,3],[0,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[13,9],[11,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[11,9],[13,10],[1,12],[5,8],[6,7]],"w":256},{"edges":[[0,3],[2,4],[13,9],[12,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[11,10],[1,13],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[12,9],[13,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[13,9],[12,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[12,9],[11,10],[2,13],[5,8],[6,7]],"w":160}]},{"shore":8199,"templates":[{"edges":[[0,3],[1,4],[11,9],[13,10],[2,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[13,9],[11,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[11,9],[13,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[2,4],[13,9],[12,10],[0,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[0,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[0,3],[2,4],[12,9],[13,10],[1,11],[5,8],[6,7]],"w":160},{"edges":[[2,3],[1,4],[11,9],[13,10],[0,12],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[11,9],[12,10],[2,13],[5,8],[6,7]],"w":256},{"edges":[[1,3],[0,4],[12,9],[13,10],[2,11],[5,8],[6,7]],"w":160},{"edges":[[1,3],[0,4],[12,9],[11,10],[2,13],[5,8],[6,7]],"w":256}]}],plant=[[0,11],[1,2],[3,7],[4,8],[5,9],[6,10],[12,13]],pMask=2049;
let stateChecks=0,badChecks=0,results=[];
for(let {shore,templates}of scenarios){
 assert.equal(coefficient(pMask,1,0,plant,templates),1);
 let n=0,bad=0;
 for(let m of perfectMatching(real)){
  let cut=m.filter(([a,b])=>bit(shore,a)!==bit(shore,b));if(cut.length!==0&&cut.length!==2)continue;
  let q=phantom.concat(m);
  for(let u=0;u<128;u++){
   let mask=0;q.forEach(([a,b],i)=>{if(bit(u,i))mask|=1<<a|1<<b});
   let colors;
   if(cut.length===0)colors=[[0,0],[1,1]];
   else {let a=bit(mask,cut[0][0]),b=bit(mask,cut[1][0]);colors=a===b?[[a,b]]:[[0,1],[1,0]];}
   let splice=lift(mask,q)||lift(all^mask,q);
   for(let [ec,fc]of colors){n++;let good=splice&&(ec!==bit(mask,4));if(!good){bad++;assert.equal(coefficient(mask,ec,fc,q,templates),0,JSON.stringify({shore,u,ec,fc,m}));}}
  }
 }
 stateChecks+=n;badChecks+=bad;results.push({shore,n,bad,terms:templates.length});
}
console.log(JSON.stringify({results,stateChecks,badChecks}));

// Explicit two-cut fixture.
const n=18,cyclePairs=xs=>xs.map((x,i)=>[x,xs[(i+1)%xs.length]]),
red=cyclePairs(range(n)),B=cyclePairs([1,3,11]),blue=cyclePairs([0,12,14,6,8]).concat(B,cyclePairs([2,4,9,7,10]),cyclePairs([5,15,17,13,16]));
const key=(a,b)=>a<b?a*n+b:b*n+a;let seen=new Set();const allEdges=red.concat(blue);for(let [a,b]of allEdges){assert(a!==b&&!seen.has(key(a,b)));seen.add(key(a,b))}
let deg=Array(n).fill(0);allEdges.forEach(([a,b])=>{deg[a]++;deg[b]++});assert(deg.every(d=>d===4));
// Remove b3 and smooth it, retaining labels for the two caps. Then delete the six motif vertices.
const W=range(n).filter(v=>v>=6&&v!==11),K=red.concat(blue).filter(([a,b])=>W.includes(a)&&W.includes(b)).map(e=>({e,kind:"base"}));
K.push({e:[10,12],kind:"redcap"});
const portVertex={0:17,1:12,2:8,6:10,10:9,11:6,12:15,13:16};
const cutEdges=K.map((x,i)=>({x,i})).filter(({x})=>(x.e[0]>=12)!==(x.e[1]>=12));assert.equal(cutEdges.length,2);const fIndex=cutEdges.find(({x})=>x.kind==="base").i;assert.equal(key(...K[fIndex].e),key(6,14));
const fixture=scenarios.find(s=>s.shore===12291);
function capGraph(t){
 let cap=Array(N),ph=Array(N).fill(-1);t.edges.forEach(([a,b],i)=>{cap[a]=[b,i];cap[b]=[a,i]});phantom.forEach(([a,b])=>{ph[a]=b;ph[b]=a});
 let used=new Set(),eff=[],capMap=Array(7).fill(-1);
 for(let a of real){if(used.has(a))continue;let v=a,labels=[];used.add(v);for(let z=0;z<=N;z++){
   let[u,i]=cap[v];assert(!used.has(u));labels.push(i);used.add(u);if(ph[u]===-1){if(portVertex[a]===portVertex[u])return null;let eidx=K.length+eff.length;eff.push({e:[portVertex[a],portVertex[u]],kind:"effective"});labels.forEach(i=>capMap[i]=eidx);break;}v=ph[u];assert(!used.has(v));used.add(v);
 }}
 if(used.size!==N)return null;assert(capMap.every(i=>i>=0));return {edges:K.concat(eff),capMap};
}
function decomp(G){
 const E=G.edges,adj=new Map(W.map(v=>[v,[]]));E.forEach(({e:[a,b]},i)=>{adj.get(a).push([b,i]);adj.get(b).push([a,i])});assert([...adj.values()].every(s=>s.length===4));
 const root=W[0],Nedge=E.length,full=(1n<<BigInt(Nedge))-1n,out=[];
 function dfs(v,vs,es){if(vs.size===W.length){for(let[dest,i]of adj.get(v))if(dest===root){let h=es|1n<<BigInt(i);if(!(h&1n))continue;let c=full^h,otherEdges=E.filter((_,j)=>c>>BigInt(j)&1n).map(x=>x.e);if(connected(W,otherEdges))out.push(h)}return}for(let[d,i]of adj.get(v))if(!vs.has(d)){vs.add(d);dfs(d,vs,es|1n<<BigInt(i));vs.delete(d)}}
 // Each labelled cycle through edge 0 has two orientations.
 dfs(root,new Set([root]),0n);return [...new Set(out)];
}
let actualDecomps=0,weightedDecomps=0,loops=0,actualTemplates=0,liftCount=0,liftedWitness=null;
for(let t of fixture.templates){let g=capGraph(t);if(!g){loops++;continue}let ds=decomp(g),cnt=0;
 for(let h of ds){let b=i=>Number(h>>BigInt(i)&1n),base=b(g.capMap[0]),w=bit(t.w,0);for(let i=1;i<7;i++)if(bit(t.w,i))w^=base^b(g.capMap[i]);if(bit(t.w,7))w^=base^b(K.length-1);if(bit(t.w,8))w^=base^b(fIndex);cnt+=w;
 if(w)for(let sideColor=0;sideColor<2;sideColor++){
   let mask=0;t.edges.forEach(([a,bp],i)=>{if(b(g.capMap[i])===sideColor)mask|=1<<a|1<<bp});
   let useRed=b(K.length-1)===sideColor,useBlue=!!bit(mask,4);if(useRed===useBlue)continue;
   let loc=range(14).map(i=>groups.findIndex(ps=>ps.includes(i)));
   for(let flags=0;flags<32;flags++){
      let chosenK=K.filter((_,i)=>b(i)===sideColor),es=chosenK.map(x=>({e:x.e,kind:x.kind}));
      for(let p of real)if(bit(mask,p))es.push({e:[loc[p],portVertex[p]],kind:"base"});
      for(let [a,c]of phantom)if(bit(mask,a)&&bit(mask,c))es.push({e:[loc[a],loc[c]],kind:a===4?"bluecap":"base"});
      for(let i=0;i<5;i++)if(bit(flags,i))es.push({e:[i,i+1],kind:"base"});
      let vv=range(n).filter(v=>v!==11),dd=Array(n).fill(0);es.forEach(({e:[a,c]})=>{dd[a]++;dd[c]++});
      if(!vv.every(v=>dd[v]===2)||!connected(vv,es.map(x=>x.e)))continue;
      let out=es.flatMap(({e:[a,c],kind})=>kind==="redcap"||kind==="bluecap"?[[a,11],[11,c]]:[[a,c]]);
      assert.equal(out.length,n);assert(out.every(([a,c])=>seen.has(key(a,c))));assert(connected(range(n),out));liftCount++;
      if(out.some(([a,c])=>!red.some(([u,v])=>key(a,c)===key(u,v))))liftedWitness??=out;
   }
 }
}
 assert.equal(cnt%2,0);actualTemplates++;actualDecomps+=ds.length;weightedDecomps+=cnt;
}
const cols=Array(n);[[0,12,14,6,8],[1,3,11],[2,4,9,7,10],[5,15,17,13,16]].forEach((vs,i)=>vs.forEach(v=>cols[v]=i));let intervalUnions=0;
for(let k=1;k<15;k++){let cuts=red.filter(([a,b])=>bit(k,cols[a])!==bit(k,cols[b])).length;if(cuts===2)intervalUnions++}
assert(liftedWitness);
let adj=Array.from({length:n},()=>[]);allEdges.forEach(([a,b])=>{adj[a].push(b);adj[b].push(a)});let cuts2=0,cuts3=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const rem=range(n).filter(x=>x!==a&&x!==b);if(!connected(rem,allEdges.filter(([x,y])=>rem.includes(x)&&rem.includes(y))))cuts2++;for(let c=b+1;c<n;c++){const rem=range(n).filter(x=>x!==a&&x!==b&&x!==c);if(!connected(rem,allEdges.filter(([x,y])=>rem.includes(x)&&rem.includes(y))))cuts3++;}}let cycleN=0,witness=null;function dfsOrig(p,m){if(p.length===n){if(adj[p.at(-1)].includes(0)&&p[1]<p.at(-1)){cycleN++;if(p.some((v,i)=>i>0&&!red.some(([a,b])=>key(a,b)===key(p[i-1],v))))witness??=p;}return}for(let v of adj[p.at(-1)])if(!(m>>v&1))dfsOrig([...p,v],m|1<<v)}dfsOrig([0],1);assert(witness);
console.log(JSON.stringify({actualTemplates,loops,actualDecomps,weightedDecomps,cycleN,witness,intervalUnions,cuts2,cuts3,liftCount,liftedWitness}));
