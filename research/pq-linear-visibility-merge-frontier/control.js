'use strict';
const assert=require('node:assert/strict');
const all=n=>Array.from({length:n},(_,i)=>i);
const member=(m,i)=>((m>>i)&1)!==0;
const pop=m=>{let c=0;for(;m;m&=m-1)c++;return c};
const seq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let seed=3241533;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
const flatten=a=>[...new Set(a.flat())];
const shuffle=a=>{a=a.slice(); for(let i=a.length-1;i>=1;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;};
function build(t,H,ded,order){
 const B=all(t).map(i=>1<<i).concat(H), rank=B.map((_,i)=>order.indexOf(i)), G=[],edges=[];
 function vertex(){G.push([]);return G.length-1;}
 function add(a,b,pay){assert(a<b); const e={a,b,pay,id:edges.length};edges.push(e);G[a].push(e);}
 const managed=all(t).map(i=>order.filter(b=>member(B[b],i)&&!ded.has(b)));
 const paths=managed.map(L=>L.map(vertex));
 const leaf=B.map(vertex);
 for(const row of paths)for(let j=1;j<row.length;j++)add(row[j-1],row[j],0);
 for(const b of order)if(!ded.has(b)){
  let pay=0;
  for(let m=0;m<t;m++)if(member(B[b],m)){
   const j=managed[m].indexOf(b);assert(j>=0);add(paths[m][j],leaf[b],pay);pay=1;
  }
 }
 const view=[];
 for(let k=0;k<=B.length;k++)view.push(all(t).map(m=>{
  const j=managed[m].findIndex(b=>rank[b]>=k);
  return (j<0?[]:[paths[m][j]]).concat(order.filter(b=>ded.has(b)&&rank[b]>=k&&member(B[b],m)).map(b=>leaf[b]));
 }));
 return {t,B,G,edges,leaf,view,rank};
}
function graphCheck(F){
 const {G,edges,t,leaf,B,rank,view}=F;
 const free=G.map(()=>0);
 for(const {a,b,pay} of edges){assert(a<b);if(!pay)assert(++free[b]<=1);}
 const reach=G.map((_,i)=>new Set([i]));
 for(let i=G.length-1;i>=0;i--)for(const {b} of G[i])for(const s of reach[b])reach[i].add(s);
 const mode=a=>new Set(flatten(a.map(x=>[...reach[x]])));
 const actual=[];
 for(let k=0;k<view.length;k++){
  actual.push([]);
  for(let m=0;m<t;m++){
   const R=mode(view[k][m]);
   const cap=leaf.reduce((z,x,b)=>z|(R.has(x)?1<<b:0),0);
   const expected=B.reduce((z,x,b)=>z|(rank[b]>=k&&member(x,m)?1<<b:0),0);assert.equal(cap,expected);
   actual[k].push(cap);
   if(k+1<view.length)assert(view[k+1][m].every(x=>R.has(x)));
  }
 }
 const S=flatten(view[0]).length, W=edges.filter(e=>e.pay).length;
 assert(view.every(v=>flatten(v).length<=S));
 return {reach,mode,actual,S,W};
}
function certificate(F,R){
 const {t,B,leaf,G,view}=F;
 const modeReach=view[0].map(R.mode), prefix=flatten(view[0]);
 const anchors=all(t).map(m=>view[0][m].find(x=>R.reach[x].has(leaf[m])));
 assert.equal(new Set(anchors).size,t);
 assert(anchors.every((x,m)=>modeReach.filter(S=>S.has(x)).length===1&&modeReach[m].has(x)));
 const paid=new Set(), discounts=new Set();
 for(let b=t;b<B.length;b++){
  const modes=all(t).filter(m=>member(B[b],m));const w=modes.length-1;
  const dest=leaf[b];
  const res=prefix.find(x=>R.reach[x].has(dest)&&modeReach.filter(S=>S.has(x)).length>=2);
  if(res!==undefined){assert(!anchors.includes(res)&&!discounts.has(res));discounts.add(res);continue;}
  const roots=modes.map(m=>view[0][m].find(x=>R.reach[x].has(dest)));
  assert.equal(new Set(roots).size,roots.length);
  assert(roots.every((x,i)=>roots.every((y,j)=>i===j||!R.reach[x].has(y))));
  const tree=new Map();
  for(let a of roots)while(a!==dest){
   const edge=G[a].find(e=>R.reach[e.b].has(dest));assert(edge);
   if(tree.has(a)){assert.equal(tree.get(a).id,edge.id);break;}
   tree.set(a,edge);a=edge.b;
  }
  const incoming=new Map();
  for(const e of tree.values()){if(!incoming.has(e.b))incoming.set(e.b,[]);incoming.get(e.b).push(e);}
  let claims=0;
  for(const [u,L] of incoming)if(L.length>=2){
   assert(modeReach.filter(S=>S.has(u)).length>=2&&R.reach[u].has(dest));
   const bill=L.filter(e=>e.pay);assert(bill.length>=L.length-1);claims+=L.length-1;
   for(const e of bill.slice(0,L.length-1)){assert(!paid.has(e.id));paid.add(e.id);}
  }
  assert.equal(claims,w);
 }
 const desc=B.slice(t).map(x=>pop(x)-1).sort((a,b)=>b-a);
 const expected=desc.slice(R.S-t).reduce((a,b)=>a+b,0);
 assert.equal(R.W,expected);
 assert(R.W>=paid.size&&discounts.size<=R.S-t);
}
function archiveControl(F,R){
 const actual=R.actual.flat();const expected=F.view.flatMap((_,k)=>all(F.t).map(m=>F.B.reduce((z,b,j)=>z|(F.rank[j]>=k&&member(b,m)?1<<j:0),0)));
 function closure(L){let r=new Set([0]);for(const a of L)r=new Set([...r,...[...r].map(x=>x|a)]);return [...r].sort((a,b)=>a-b);}
 assert.deepEqual(closure(actual),closure(expected));
 return closure(actual).length;
}
function allLinear(t){
 const L=all(1<<t).filter(s=>pop(s)>=2), E=[];
 for(let word=0;word<1<<L.length;word++){
  const H=L.filter((_,i)=>member(word,i));
  if(H.every((a,i)=>H.slice(i+1).every(b=>pop(a&b)<=1)))E.push(H);
 }
 return E;
}
function minSubset(H,s){
 let z=Infinity;
 for(let x=0;x<1<<H.length;x++)if(pop(x)<=s)
  z=Math.min(z,H.reduce((q,e,i)=>q+(member(x,i)?0:pop(e)-1),0));
 return z;
}
let geo=0, plans=0, cuts=0, unions=0;
for(const t of [2,3,4])for(const H of allLinear(t)){
 geo++;
 const ids=all(H.length).sort((a,b)=>pop(H[b])-pop(H[a])||a-b);
 for(let s=0;s<=H.length;s++){
  const chosen=new Set(ids.slice(0,s).map(i=>i+t));
  for(const order of [all(t+H.length),shuffle(all(t+H.length))]){
   const F=build(t,H,chosen,order),R=graphCheck(F);
   certificate(F,R);assert.equal(R.W,minSubset(H,s));
   plans++;cuts+=F.view.length;unions+=archiveControl(F,R);
  }
 }
}
// Fully exhaustive static witness: five temporally ordered vertices,
// roots 0/1, private terminal labels 2/3, shared terminal label 4.
let statusWords=0,staticRooms=0,minimum=Infinity;
for(let word=0;word<3**10;word++){
 statusWords++;
 const E=[],free=all(5).map(()=>0);let t=word;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  const z=t%3;t=(t-z)/3;
  if(z){E.push([i,j,z-1]);if(z===1)free[j]++;}
 }
 if(free.some(v=>v>1))continue;
 const r=all(5).map(i=>1<<i);
 for(let i=4;i>=0;i--)for(const [a,b] of E)if(a===i)r[a]|=r[b];
 if((r[0]&28)!==20||(r[1]&28)!==24)continue;
 staticRooms++;minimum=Math.min(minimum,E.reduce((n,e)=>n+e[2],0));
}
assert.equal(minimum,1);
const nonlinear={B:[1,2,3,3],source:[0,1],edges:[[0,2,0],[1,2,1],[0,3,0],[1,4,0],[2,5,0],[2,6,0]]};
function toy(N,E,seeds,leaves){
 const r=all(N).map(i=>1<<i), f=all(N).map(()=>0);
 for(let i=N-1;i>=0;i--)for(const [a,b,p] of E)if(a===i){r[a]|=r[b];if(!p)f[b]++;}
 return {f,cap:seeds.map(xs=>leaves.reduce((z,b,k)=>z|(xs.some(s=>member(r[s],b))?1<<k:0),0))};
}
assert.deepEqual(toy(7,nonlinear.edges,[[0],[1]],[3,4,5,6]).cap,[13,14]);
assert.equal(nonlinear.edges.reduce((n,e)=>n+e[2],0),1);
const zero=[[0,2,0],[1,2,0],[0,3,0],[1,4,0]];
const z=toy(5,zero,[[0],[1]],[3,4,2]);assert.deepEqual(z.cap,[5,6]);assert.equal(z.f[2],2);
// Resident 2 is observed directly only by second mode, but its leaf can be
// derived by the first. This is the type of extra seed the lower bound counts.
const mediated=toy(5,[[0,2,0],[0,3,0],[1,4,0]],[[0],[1,2]],[3,4,2]);
assert.deepEqual(mediated.cap,[5,6]);
const H=[15,49,82,100,72,24];assert(H.every((a,i)=>H.slice(i+1).every(b=>pop(a&b)<=1)));
const weights=H.map(v=>pop(v)-1).sort((a,b)=>b-a);
const curve=all(7).map(s=>weights.slice(s).reduce((a,b)=>a+b,0));
assert.deepEqual(curve,[11,8,6,4,2,1,0]);
const copies=12, cap=96, w=weights.flatMap(x=>all(copies).map(()=>x)).sort((a,b)=>b-a).slice(cap-7*copies).reduce((a,b)=>a+b,0);
assert.equal(w,96);
console.log('exact linear visibility families, plans, cuts, distinct unions checked:',geo,plans,cuts,unions);
console.log('static ternary edge words, feasible, optimal paid:',statusWords,staticRooms,minimum);
console.log('one-coordinate frontier:',JSON.stringify(curve));
console.log('12 coordinates: protected words / extra wrapped words',cap,w,'separate bank protected words',copies*(7+H.length));
console.log('PASS abstract visibility, archive unions, merge certificates, and limits');
