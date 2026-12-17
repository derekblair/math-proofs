'use strict';
const assert=require('node:assert/strict');
const labels=[0,2,5,6,2,1,3,2,4,3,6,4,5,0,1,6,0,3,5,1,4], ring=21,n=28,F=(1<<n)-1,b=i=>1<<i;
const edges=labels.flatMap((a,i)=>[[i,(i+1)%ring],[i,ring+a]]);
const N=Array.from({length:n},()=>[]);
for(let i=0;i<edges.length;i++){const [u,v]=edges[i];N[u].push(v);N[v].push(u);}
assert(N.every(a=>a.length===3&&new Set(a).size===3));
const groupEdges=new Set(labels.map((a,i)=>{const z=labels[(i+1)%ring];assert(a!==z);return 7*Math.min(a,z)+Math.max(a,z);}));
assert.equal(groupEdges.size,21);
let connectivityChecks=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 const seen=new Set(), q=[Array.from({length:n},(_,x)=>x).find(x=>x!==i&&x!==j)];seen.add(q[0]);
 for(let h=0;h<q.length;h++)for(const u of N[q[h]])if(u!==i&&u!==j&&!seen.has(u)){seen.add(u);q.push(u);}
 assert.equal(q.length,n-2);connectivityChecks++;
}
const closed=N.map((a,i)=>a.reduce((s,j)=>s|b(j)|N[j].reduce((u,k)=>u|b(k),0),b(i)));
const omissions=Array(8).fill(0),cores=Array(8).fill(0);let nodes=0;
function bitCount(x){let c=0;for(;x;x&=x-1)c++;return c;}
function exactCore(T,sz){
 const V=F^T,start=31-Math.clz32(V&-V);
 function dfs(u,S,previous,first){
  nodes++;if(S===V){
   if(first<u&&N[u].includes(start))cores[sz]++;
   return;
  }
  for(const j of N[u])if((V&b(j))&&!(S&b(j)))dfs(j,S|b(j),u,first<0?j:first);
 }
 dfs(start,b(start),-1,-1);
}
function packs(S,T,k){
 if(k>=5){omissions[k]++;exactCore(T,k);}
 for(let a=S;a;a&=a-1){if(k+bitCount(a)<5)break;
  const h=a&-a,u=31-Math.clz32(h);packs((a^h)&~closed[u],T|h,k+1);
 }
}
packs(F,0,0);
assert.deepEqual(omissions.slice(5),[354,26,1]);
assert.deepEqual(cores.slice(5),[2,0,1]);

function lineCycles(C){
 const lookup=(a,b)=>edges.findIndex(([u,v])=>u===a&&v===b||u===b&&v===a),vs=new Set(C);
 const inherited=C.map((v,i)=>lookup(v,C[(i+1)%C.length]));
 assert(inherited.every(i=>i>=0));const used=new Set(inherited);
 const remaining=edges.map((_,i)=>i).filter(e=>!used.has(e));
 const chords=remaining.filter(e=>edges[e].every(v=>vs.has(v)));
 const free=new Map(chords.map((e,j)=>[e,j])),cycles=[];
 for(let bits=0;bits<1<<chords.length;bits++){
  const insert=new Map();
  for(const e of remaining){
   const [a,b]=edges[e], j=free.get(e);
   const v=j===undefined?(vs.has(a)?a:b):bits>>j&1?b:a;
   assert(vs.has(v)&&!insert.has(v)); insert.set(v,e);
  }
  const H=[];for(let i=0;i<C.length;i++){const v=C[i];if(insert.has(v))H.push(insert.get(v));H.push(inherited[i]);}
  assert.equal(H.length,edges.length);assert.equal(new Set(H).size,H.length);
  const E=H.map((e,i)=>{const f=H[(i+1)%H.length];
   assert(edges[e].some(x=>edges[f].includes(x)));return Math.min(e,f)*edges.length+Math.max(e,f);
  }).sort((a,b)=>a-b);cycles.push(E);
 }
 assert.equal(new Set(cycles.map(e=>e.join(","))).size,cycles.length);
 return cycles;
}
const planted=lineCycles(Array.from({length:ring},(_,i)=>i));
const alt=lineCycles([0,1,23,4,3,27,10,9,24,6,7,8,25,11,12,26,18,19,22,14,15,16,21]);
assert.equal(planted.length,1);assert.equal(alt.length,16);
const universe=Array.from(new Set(alt.flat().concat(planted[0]))).sort((a,b)=>a-b);
const cohort=alt.map(q=>new Set(q));
let markChecks=0;
for(let t=0;t<=3;t++){function marks(a,k,ind){
 if(!k){const n=cohort.filter(H=>a.every(e=>H.has(e))).length;
  assert.equal(n%(t===2?4:2),0);markChecks++;return;}
 for(let i=ind;i+k<=universe.length;i++)marks(a.concat(universe[i]),k-1,i+1);
}marks([],t,0);}
console.log({omissions:omissions.slice(5),cores:cores.slice(5),pathNodes:nodes,connectivityChecks,altFiber:alt.length,markChecks});
