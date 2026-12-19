'use strict';
const assert=require('node:assert/strict');
const f10=[[208,672,448,896,769,258,517,15,60,90],[336,224,448,896,641,770,519,30,45,120],[240,240,960,960,771,771,15,15,60,60],[240,480,960,896,769,515,7,15,30,60],[720,480,832,896,257,514,7,11,30,45],[208,480,320,896,769,514,519,11,30,120],[336,224,384,960,641,770,11,30,45,56],[368,224,416,960,641,519,11,30,13,56],[208,480,960,640,769,514,7,15,22,60],[208,224,448,896,769,770,519,15,60,120],[80,224,448,768,897,770,519,22,60,120],[80,224,448,832,897,770,15,22,60,56],[112,224,480,832,897,519,15,22,28,56],[96,240,480,832,770,519,15,6,28,56],[720,480,448,640,257,514,7,15,534,297],[592,224,448,768,385,770,7,534,60,169],[624,224,480,832,385,7,15,534,28,137],[616,240,480,385,770,7,7,526,28,145],[616,480,832,385,768,3,7,522,30,149]];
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
const triple={};
for(const d of [8,9]){
 triple[d]=new Set();
 for(const [W,t] of prepared[d])for(const i of V(W.length))for(const j of ns(W[i],W.length))for(const k of ns(W[i],W.length)){
  if(j<k&&!edge(W,j,k))triple[d].add(t[i]+':'+[t[j],t[k]].sort().join(','));
 }
}
function quick(G,typ){
 for(let i=0;i<5;i++)for(const [u,x] of [[L(i),C],[R(i),D]]){
  const a=pop(G[u]&G[x]),b=[pop(G[u]&G[P(i+1)]),pop(G[u]&G[P(i-1)])].sort().join(',');
  if(!triple[typ?.includes(u)?9:8].has(a+':'+b))return false;
 }
 return true;
}

let hit=0,miss=0;
function fitOrd(G,u,ds){
 const nb=ns(G[u]), k=nb.length;
 if(k>ds[u])return false;
 const avail=ds[u]-k;
 const intervals=nb.map(v=>[pop(G[u]&G[v]),pop(G[u]&G[v])+Math.min(avail,ds[v]-pop(G[v]))]);
 if(intervals.some(([a,b])=>b<2||a>4))return false;
 const A=nb.map(v=>nb.reduce((m,e,i)=>m|(edge(G,v,e)<<i),0));
 const key=A.join(',')+'|'+intervals.map(([a,b])=>a+':'+b).join(',');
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

function signatures(G,u,ds,mode){
 const neighbours=ns(G[u]), n=neighbours.length, avail=ds[u]-n, A=neighbours.map(v=>neighbours.reduce((m,e,i)=>m|(edge(G,v,e)<<i),0));
 const lower=neighbours.map(v=>pop(G[u]&G[v]));
 const upper=neighbours.map((v,i)=>lower[i]+Math.min(avail,ds[v]-pop(G[v])));
 const opts=new Map();
 for(const [W,d] of prepared[ds[u]]){
  const im=[];
  function rec(i,used){
   if(i===n){
    const codes=im.map(j=>d[j]), miss=V(W.length).filter(s=>!(used>>s&1)).map(s=>im.reduce((m,t,i)=>m|(edge(W,s,t)<<i),0)).sort((a,b)=>a-b);
    opts.set(codes.join('')+'|'+miss.join(','),{codes,miss}); return;
   }
   for(let j=0;j<W.length;j++)if(!(used>>j&1)&&lower[i]<=d[j]&&d[j]<=upper[i]&&(!mode||true)){
    if(im.some((u,k)=>edge(W,u,j)!==edge(A,k,i)))continue;
    im.push(j);rec(i+1,used|1<<j);im.pop();
   }
  }
  rec(0,0);
 }
 return {neighbours,opts:[...opts.values()]};
}
function jointly(G,ds){
 const extra=V(n-7).map(i=>i+7), cards={};
 for(const i of extra)cards[i]=signatures(G,i,ds,0);
 const selected={}, choices={};
 for(const i of extra)choices[i]=cards[i].opts;
 function rec(){
  const left=extra.filter(i=>!selected[i]);
  if(!left.length)return true;
  let which=null,vv=null;
  for(const i of left){
   const aa=choices[i].filter(o=>extra.every(j=>!selected[j]||!edge(G,i,j)||o.codes[cards[i].neighbours.indexOf(j)]===selected[j].codes[cards[j].neighbours.indexOf(i)]));
   if(!aa.length)return false;
   if(!vv||aa.length<vv.length){which=i;vv=aa;}
  }
  for(const o of vv){selected[which]=o;if(rec())return true;delete selected[which];}
  return false;
 }
 return rec();
}
function fits(G,typ){

 const ds=V(n).map(()=>8);ds[0]=ds[1]=10;
 if(typ)for(const i of typ)ds[i]=9;
 if(V(n).some(i=>pop(G[i])>ds[i]))return false;
 const extra=V(n-7).map(i=>i+7).sort((a,b)=>pop(G[b])-pop(G[a]));
 for(const i of extra)if(!fitOrd(G,i,ds))return false;
 return jointly(G,ds);
}
function enumerate(l,r,mode){
 const G=base(l,r), stat={blocks:0,viableBlocks:0,graphs:0,ok:{}};const examples={};
 const W=tests.filter(([w])=>r===5||w==='300000').map(([w])=>[w,types(G,w,r)]);
 let supported;
 function selectBlock(){supported=W.map(([w,t])=>[w,t.filter(typ=>quick(G,typ))]);if(supported.every(([,t])=>!t.length))return;stat.viableBlocks++;assignFree(0);}
 function final(){
  stat.graphs++;
  // Reject known four-cliques. At most two slots can be from either peripheral side.
  for(const i of V(5))for(const j of V(5))if(edge(G,L(i),R(j))){
   const m=G[L(i)]&G[R(j)];
   if(ns(m).some(a=>G[a]&m))return;
  }
  for(const [w,TT] of supported)for(const t of TT)if(fits(G,t)){stat.ok[w]=(stat.ok[w]||0)+1;(examples[w]??=[]).push([G.slice(),t]);}
 }
 const assignFree=i=>{
  if(i===free.length){final();return;}
  assignFree(i+1);
  const [a,b]=free[i],x=L(a),y=R(b);
  // All vertices have degree at most 9 except the two already full parents.
  if(pop(G[x])>=9||pop(G[y])>=9)return;
  join(G,x,y);assignFree(i+1);clear(G,x,y);
 };
 if(mode===0){
  const path=i=>{
   if(i===5){stat.blocks++;selectBlock();return;}
   const poss=ts.filter(m=>Boolean(m&1)===Boolean(edge(G,L(i-1),R(i-1)))&&Boolean(m&8)===Boolean(edge(G,L(i+1),R(i+1))));
   for(const m of poss){
    const es=block[i].filter((_,k)=>[1,2].includes(k)&&(m>>k&1));
    for(const [a,b] of es)join(G,L(a),R(b));
    path(i+1);
    for(const [a,b] of es)clear(G,L(a),R(b));
   }
  };
  for(let m=0;m<32;m++){for(const i of V(5))if(m>>i&1)join(G,L(i),R(i));path(0);for(const i of V(5))if(m>>i&1)clear(G,L(i),R(i));}
 }else{
  const constrained=sourcePairs.filter(([i,j])=>![1,4].includes((i-j+5)%5));
  for(let m=0;m<1<<constrained.length;m++){
   const vv=Array.from({length:5},()=>0);
   for(const [k,[a,b]] of constrained.entries())if(m>>k&1)vv[a]|=1<<b;
   const valid=block.every(B=>ts.includes(B.reduce((j,[a,b],i)=>j|(((vv[a]>>b)&1)<<i),0)));
   if(!valid)continue;
   stat.blocks++;
   for(const [k,[a,b]] of constrained.entries())if(m>>k&1)join(G,L(a),R(b));
   selectBlock();
   for(const [k,[a,b]] of constrained.entries())if(m>>k&1)clear(G,L(a),R(b));
  }
 }
 return {stat,examples};
}

function normalizeTen(){
 const full=base(5,5),sparse=base(0,5), pts=V(5).map(P).concat(V(5).map(L));
 const expected=[full,sparse].map(G=>pts.map(a=>pts.reduce((m,b,j)=>m|(edge(G,a,b)<<j),0)).join(','));
 let hits=V(2).map(()=>0);
 for(const W of f10){
  const H=W.reduce((m,x,i)=>m|(pop(x)===4?1<<i:0),0);
  for(let T=H;T;T=(T-1)&H){
   const I=ns(T,10);
   if(I.length!==5||I.some(i=>pop(W[i]&T)!==2))continue;
   const seq=[I[0],ns(W[I[0]]&T)[0]];
   while(seq.length<5){const v=ns(W[seq.at(-1)]&T).find(j=>j!==seq.at(-2));assert(!seq.includes(v));seq.push(v);}
   assert(edge(W,seq[0],seq[4]));
   const J=V(10).filter(i=>!(T>>i&1)), jjj=V(5).map(i=>J.filter(j=>(W[j]&T)===((1<<seq[(i+1)%5])|(1<<seq[(i+4)%5]))));
   assert(jjj.every(a=>a.length===1));
   const A=jjj.flat(), baseW=seq.concat(A), k=expected.findIndex((x,i)=>V(5).some(js=>{
    const z=V(5).map(t=>seq[(t+js)%5]).concat(V(5).map(t=>A[(t+js)%5]));
    return z.map(a=>z.reduce((m,b,h)=>m|(edge(W,a,b)<<h),0)).join(',')===x;
   }));
   assert(k>=0);hits[k]++;
  }
 }
 assert.deepEqual(hits,[32,1]);console.log('normalized ten-parent C5 links (full/sparse slots):',hits.join('/'));
}
normalizeTen();
const pieces=[[5,5],[0,5],[5,0],...V(5).map(i=>[0,i])];
for(const [a,b] of pieces){
 if(process.env.PIECE&&process.env.PIECE!==''+a+b)continue;
 const A=enumerate(a,b,0),B=enumerate(a,b,1);
 assert.deepEqual(A.stat,B.stat);
 const pack=r=>Object.fromEntries(Object.entries(r.examples).sort().map(([t,L])=>[t,L.map(v=>JSON.stringify(v)).sort()]));
 assert.deepEqual(pack(A),pack(B));
 if(a!==5||b!==5)assert.deepEqual(Object.keys(A.stat.ok),[]);
 else{
  assert.deepEqual(A.stat.ok,{'200030':5,'300000':13,'000030':5,'003030':5});
  const diag=base(5,5);for(let i=0;i<5;i++)join(diag,L(i),R(i));
  for(const [w,X] of Object.entries(A.examples))for(const [G,typ] of X){
   if(G.every((g,i)=>g===diag[i]))continue;
   assert.equal(w,'300000');
   const ds=G.map(()=>8);ds[C]=ds[D]=10;
   const extra=V(10).map(i=>i+7).filter(i=>pop(G[i])===7);
   assert(extra.length>0);
   assert(extra.every(i=>signatures(G,i,ds,0).opts.every(o=>o.miss.length===1&&o.miss[0]===120)));
   const cmp=extra.reduce((m,i)=>m|1<<i,0), reach=[extra[0]];
   for(let t=0;t<reach.length;t++)for(const j of ns(cmp&G[reach[t]]))if(!reach.includes(j))reach.push(j);
   assert.equal(reach.length,extra.length);
   const peripheral=((1<<17)-1)^((1<<7)-1);
   assert.equal(extra.reduce((m,i)=>m|1<<i|G[i],0)&peripheral,peripheral);
  }
 }
 console.log(a,b,JSON.stringify(A.stat));
}
console.log('PASS normalized ring-collar cross structures, memo',hit,miss);
