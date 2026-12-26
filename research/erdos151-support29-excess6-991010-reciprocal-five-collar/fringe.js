'use strict';
const assert=require('node:assert/strict');
const ord=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],[112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
const f9=[[112,224,448,384,385,259,7,30,60],[112,416,192,192,385,3,269,30,82],[112,224,448,320,385,259,15,22,60],[112,224,448,448,385,259,15,30,60]];
const n=17,pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;}, V=n=>Array.from({length:n},(_,i)=>i), ns=(m,n=17)=>V(n).filter(i=>m>>i&1);
const C=0,D=1,P=i=>2+(i+5)%5,L=i=>7+(i+5)%5,R=i=>12+(i+5)%5;
const edge=(G,a,b)=>(G[a]>>b)&1;
function join(G,a,b){assert(a!==b&&!edge(G,a,b));G[a]|=1<<b;G[b]|=1<<a;}
function clear(G,a,b){G[a]^=1<<b;G[b]^=1<<a;}
function base(l,r){
 const G=V(n).map(()=>0);
 for(let i=0;i<5;i++){
  join(G,C,P(i));join(G,D,P(i));join(G,P(i),P(i+1));
  join(G,C,L(i));join(G,D,R(i));
  for(const d of [-1,1]){join(G,L(i),P(i+d));join(G,R(i),P(i+d));}
  if(l===5||l===i)join(G,L(i),L(i+1));
  if(r===5||r===i)join(G,R(i),R(i+1));
 }
 return G;
}
const ts=V(16).filter(m=>[m&3,m&12,m&5,m&10].every(Boolean));
assert.equal(ts.length,7);
const sourcePairs=V(5).flatMap(i=>V(5).map(j=>[i,j]));
const free=sourcePairs.filter(([i,j])=>[1,4].includes((i-j+5)%5));
const block=V(5).map(i=>[[i+4,i+4],[i+4,i+1],[i+1,i+4],[i+1,i+1]].map(([a,b])=>[(a%5),(b%5)]));
const tests = [
 ['300000',[]],['000030',[1]],['200030',[1]],['003030',[0,1]],
];
const prepared={8:ord.map(W=>[W,W.map(pop)]),9:f9.map(W=>[W,W.map(pop)])};
function types(G,w,r){
 const d=V(n).map(()=>8);d[0]=d[1]=10;
 if(w==='300000')return [null];
 if(r!==5)return [];
 if(w==='003030')return V(5).flatMap(i=>V(5).filter(j=>j>i&&!edge(G,R(i),R(j))).map(j=>[R(i),R(j)]));
 return V(5).map(i=>[R(i)]);
}
const caches={8:new Map(),9:new Map()};
let hit=0,miss=0;
function fitOrd(G,u,ds,mode){
 const nb=ns(G[u],G.length), k=nb.length;
 if(k>ds[u])return false;
 const avail=ds[u]-k;
 for(const W of ord){
 const lo=V(8).filter(u=>pop(W[u])===2), h=V(8).filter(u=>pop(W[u])===4);
 for(const i of lo){
  assert(lo.filter(j=>edge(W,i,j)).length<=1); // in particular four low slots cannot form C4
  for(const j of lo)if(i<j&&W[i]===W[j]){
   assert.equal(h.length,2);assert.equal(W[i],h.reduce((m,x)=>m|1<<x,0));
  }
 }
}
let f9Twin=0;
for(const W of f9){
 const lo=V(9).filter(u=>pop(W[u])===2),h=V(9).filter(u=>pop(W[u])===4);
 for(const i of lo)for(const j of lo)if(i<j&&W[i]===W[j]){
  f9Twin++;assert.equal(lo.length,3);assert.equal(h.length,2);
  assert.equal(W[i],h.reduce((m,x)=>m|1<<x,0));
  const t=lo.find(x=>x!==i&&x!==j);
  for(const u of h)assert.equal(pop(W[u]&W[t]),1);
 }
}
assert.equal(f9Twin,1);
const intervals=nb.map(v=>[pop(G[u]&G[v]),pop(G[u]&G[v])+Math.min(avail,ds[v]-pop(G[v]))]);
 if(intervals.some(([a,b])=>b<2||a>4))return false;
 const A=nb.map(v=>nb.reduce((m,e,i)=>m|(edge(G,v,e)<<i),0));
 const key=mode+'|'+A.join(',')+'|'+intervals.map(([a,b])=>a+':'+b).join(',');
 const cache=caches[ds[u]], prev=cache.get(key);if(prev!==undefined){hit++;return prev;}
 miss++;
 for(const [W,d] of prepared[ds[u]]){
  const pos=V(k).map(i=>d.reduce((m,t,j)=>m|(intervals[i][0]<=t&&t<=intervals[i][1]?1<<j:0),0));
  if(pos.some(x=>!x))continue;
  const im=V(k).map(()=>-1);
  const go=(left,used)=>{
   if(!left)return true;
   let idx=-1, options=0, m=99;
   for(const a of ns(left,k)){
    if(mode&&idx>=0)break;
    let u=pos[a]&~used;
    for(const b of ns(((1<<k)-1)^left,k))u&=(A[a]>>b&1)?W[im[b]]:~W[im[b]];
    if(!u)return false;
    if(pop(u)<m){m=pop(u);idx=a;options=u;}
   }
   for(const i of ns(options,W.length)){im[idx]=i;if(go(left^(1<<idx),used|(1<<i)))return true;}
   im[idx]=-1;return false;
  };
  if(go((1<<k)-1,0)){cache.set(key,true);return true;}
 }
 cache.set(key,false);return false;
}

const intervals=V(5).flatMap(i=>[2,3,4].map(k=>V(k).reduce((m,t)=>m|1<<((i+t)%5),0))).sort((a,b)=>a-b);
const iv=new Set(intervals);assert.equal(iv.size,15);
const form=a=>a.slice().sort((a,b)=>a-b).join(',');
function covers0(){
 const out=new Set(),left=V(5).map(()=>2);
 function rec(i,seq){
  if(left.every(x=>!x)){out.add(form(seq));return;}
  for(let j=i;j<intervals.length;j++){
   const I=intervals[j],J=ns(I,5);if(J.some(k=>!left[k]))continue;
   J.forEach(k=>left[k]--);seq.push(I);rec(j,seq);seq.pop();J.forEach(k=>left[k]++);
  }
 }
 rec(0,[]);return out;
}
function covers1(){
 const out=new Set(), groups=[];
 function rec(t){
  if(t===10){
   if(groups.every(x=>iv.has(x)))out.add(form(groups));return;
  }
  const b=1<<(t>>1);
  for(let j=0;j<groups.length;j++)if(!(groups[j]&b)&&pop(groups[j])<4){
   groups[j]|=b;rec(t+1);groups[j]^=b;
  }
  if(groups.length<5){groups.push(b);rec(t+1);groups.pop();}
 }
 rec(0);return out;
}
const Z=[...covers0()].sort();assert.deepEqual(Z,[...covers1()].sort());
console.log('fringe interval multiset covers',Z.length);
const W=[['300000',[]],['000030',[0]],['200030',[0]],['003030',[0,2]]];
function run(w,mark,options,mode){
 const stat={words:0,extras:0,graphs:0,pass:0},live=[];
 for(const key of options){
  stat.words++;
  const I=key.split(',').map(Number), graph=base(5,5).concat(I.map(()=>0));
  for(let i=0;i<5;i++)join(graph,L(i),R(i));
  const ss=V(5).map(i=>V(I.length).filter(j=>I[j]>>i&1));
  assert(ss.every(J=>J.length===2));
  for(let i=0;i<5;i++)for(const a of ss[i]){join(graph,L(i),17+a);join(graph,R(i),17+a);}
  const F=V(I.length).flatMap(a=>V(I.length).filter(b=>b>a&&!ss.some(J=>J.includes(a)&&J.includes(b))).map(b=>[a+17,b+17]));
  function check(){
   stat.extras++;
   const f9outside=w==='300000'?[[],...V(I.length).map(a=>[17+a]),...V(I.length).flatMap(a=>V(I.length).filter(b=>b>a).map(b=>[17+a,17+b]))]:w==='003030'?[[]]:[[],...V(I.length).map(a=>[17+a])];
   function optEdge(i){
    if(i<F.length){const [a,b]=F[i];optEdge(i+1);join(graph,a,b);optEdge(i+1);clear(graph,a,b);return;}
    for(const typ of f9outside){
     if(typ.length){
      if(w!=='300000'&&Boolean(edge(graph,R(0),typ[0]))!==(w==='200030'))continue;
      if(w==='300000'&&typ.length===2&&!edge(graph,typ[0],typ[1]))continue;
     }else if(w==='200030')continue;
     const ds=graph.map(()=>8);ds[C]=ds[D]=10;for(const u of mark)ds[R(u)]=9;for(const u of typ)ds[u]=9;
     if(graph.some((a,u)=>pop(a)>ds[u]))continue;
     if(w==='200030'&&pop(graph[R(0)]&graph[typ[0]])!==3)continue;
     stat.graphs++;
     if(graph.some((a,i)=>i>=7&&!fitOrd(graph,i,ds,mode)))continue;
     if(graph.some((a,i)=>ns(a,graph.length).some(j=>i<j&&ns(a&graph[j],graph.length).some(k=>graph[k]&a&graph[j]))))continue;
     stat.pass++;live.push([I,mark,typ,graph.slice()]);
    }
   }
   optEdge(0);
  }
  function addExtra(k){
   if(k===mark.length){check();return;}
   const i=mark[k], cand=new Set([...ss[(i+4)%5],...ss[(i+1)%5]]);
   for(const f of cand)if(!ss[i].includes(f)){join(graph,R(i),17+f);addExtra(k+1);clear(graph,R(i),17+f);}
  }
  addExtra(0);
 }
 return {stat,live};
}
for(const [w,mark] of W){const a=run(w,mark,Z,0),b=run(w,mark,Z,1);assert.deepEqual(a,b);assert.equal(a.stat.pass,0);console.log(w,JSON.stringify(a.stat),JSON.stringify(a.live));}
console.log('PASS identity-collar witness interval probes');
