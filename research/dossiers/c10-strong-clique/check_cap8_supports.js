"use strict";
function check() {
// Generate ambient support graphs up to isomorphism preserving the specified matching.
// A graph is an array of neighbor masks. The matched partner of vertex i is i ^ 1.

const pop = x => {let k=0;while(x){x&=x-1;k++;}return k;};
const each = function*(x){while(x){const b=x&-x;x^=b;yield 31-Math.clz32(b);}};
function path(s,a,b,steps,seen){
 if(steps===1)return !!(s[a]&(1<<b));
 for(const v of each(s[a]&~seen))if(path(s,v,b,steps-1,seen|(1<<v)))return true;
 return false;
}
function add(s,a,b){
 if(pop(s[a])>=8||pop(s[b])>=8||path(s,a,b,9,(1<<a)|(1<<b)))return false;
 s[a]|=1<<b;s[b]|=1<<a;return true;
}
function clear(s,a,b){s[a]^=1<<b;s[b]^=1<<a;}
function index(){return new Map();}
function insert(d,s){
 let colors=s.map((m,i)=>pop(m)*8+pop(s[i^1]));
 for(let r=0;r<2;r++){
  const sig=s.map((m,i)=>[colors[i],colors[i^1],Array.from(each(m)).map(v=>colors[v]).sort((a,b)=>a-b).join(',')].join(':'));
  const u=[...new Set(sig)].sort();
  colors=sig.map(x=>u.indexOf(x));
  if(r===1){
   const key=sig.slice().sort().join(';');
   let bucket=d.get(key);
   if(!bucket){bucket=[];d.set(key,bucket);}
   for(const old of bucket)if(iso(s,old.s,colors,old.colors))return;
   bucket.push({s:s.slice(),colors});
  }
 }
}
function iso(a,b,c,d){
 let order=Array.from({length:a.length/2},(_,i)=>i*2), maps=Array(a.length).fill(-1);
 const options=order.map(x=>d.map((l,y)=>l===c[x]&&d[y^1]===c[x^1]?y:-1).filter(y=>y>=0));
 order.sort((x,y)=>options[x/2].length-options[y/2].length);
 function dfs(i,used){
  if(i===order.length)return true;
  const x=order[i];
  for(const y of options[x/2]){
   if(used&(1<<(y>>1)))continue;
   if(!order.slice(0,i).every(z=>[z,z^1].every(w=>!!(a[x]&(1<<w))===!!(b[y]&(1<<maps[w]))&&!!(a[x^1]&(1<<w))===!!(b[y^1]&(1<<maps[w])))))continue;
   maps[x]=y;maps[x^1]=y^1;
   if(dfs(i+1,used|(1<<(y>>1))))return true;
  }
  return false;
 }
 return dfs(0,0);
}
function flat(d){return [...d.values()].flat().map(x=>x.s);}
function genskeleton(k,old){
 const d=index();
 for(const s0 of old){
  const a=2*k-2,b=a+1,s=[...s0,1<<b,1<<a];
  function loop(i){
   if(i===a){insert(d,s);return;}
   for(const x of [i,i+1])for(const y of [a,b])if(add(s,x,y)){loop(i+2);clear(s,x,y);}
  }
  loop(0);
 }
 return flat(d);
}
function complete(bank){
 let layer=index();
 for(const s of bank)insert(layer,s);
 const all=[];
 while(layer.size){
  const next=index();
  for(const s of flat(layer)){
   all.push(s);
   for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++){
    if(s[i]&(1<<j))continue;
    if(add(s,i,j)){insert(next,s);clear(s,i,j);}
   }
  }
  layer=next;
 }
 return all;
}


function fastPath(s,a,b,steps,seen){
 if(steps===1)return !!(s[a]&(1<<b));
 let candidates=s[a]&~seen;
 while(candidates){
  const bit=candidates&-candidates; candidates^=bit;
  const v=31-Math.clz32(bit);
  if(fastPath(s,v,b,steps-1,seen|bit))return true;
 }
 return false;
}
const mix = x => Math.imul(x^x>>>16, 1103515245) ^ Math.imul(x^x>>>11, 2654435761);
function fastColors(s){
 let c=s.map((m,i)=>pop(m)+8*pop(s[i^1]));
 for(let j=0;j<3;j++){
  const g=c.map(mix), next=[];
  for(let i=0;i<c.length;i++){
   let h=0, k=0, m=s[i];
   while(m){const b=m&-m;m^=b;const d=g[31-Math.clz32(b)];h=(h+d)|0;k^=d;}
   next.push(mix(g[i]+Math.imul(g[i^1],2731)+Math.imul(h,8089)+Math.imul(k,1619)));
  }
  c=next;
 }
 return c;
}
function fastIso(a,b,c,d){
 const n=a.length, pairs=[], options=[];
 for(let x=0;x<n;x+=2){
  let opts=0;
  for(let y=0;y<n;y++)if(d[y]===c[x]&&d[y^1]===c[x^1])opts|=1<<y;
  if(!opts)return false;
  pairs.push(x);options[x]=opts;
 }
 pairs.sort((x,y)=>pop(options[x])-pop(options[y]));
 const mapped=new Int8Array(n);
 function go(i,used){
  if(i===pairs.length)return true;
  const x=pairs[i];let remaining=options[x]&~used;
  next: while(remaining){
   const bit=remaining&-remaining;remaining^=bit;const y=31-Math.clz32(bit);
   for(let j=0;j<i;j++){
    const z=pairs[j], w=mapped[z];
    if((a[x]>>z&3)!==((b[y]>>w&1)|((b[y]>>(w^1)&1)<<1)))continue next;
    if((a[x^1]>>z&3)!==((b[y^1]>>w&1)|((b[y^1]>>(w^1)&1)<<1)))continue next;
   }
   mapped[x]=y;
   if(go(i+1,used|(3<<(y&~1))))return true;
  }
  return false;
 }
 return go(0,0);
}
function fstInsert(d,s){
 const colors=fastColors(s), key=colors.slice().sort((a,b)=>a-b).join(',');
 let bucket=d.get(key);
 if(!bucket){bucket=[];d.set(key,bucket);}
 for(const old of bucket)if(fastIso(s,old.s,colors,old.colors))return;
 bucket.push({s:s.slice(),colors});
}
function* fastComplete(bank){
 let layer=new Map();
 for(const s of bank)fstInsert(layer,s);
 while(layer.size){
  const current=flat(layer);yield current;
  const next=new Map(), attempted=new Set();
  for(const s of current){
   const open=s.map(x=>pop(x)<8);
   for(let i=0;i<s.length;i++)if(open[i])for(let j=i+1;j<s.length;j++){
    if(!open[j]||s[i]&(1<<j))continue;
    s[i]|=1<<j;s[j]|=1<<i;
    const key=String.fromCharCode(...s);
    if(!attempted.has(key)){
     attempted.add(key);
     if(!fastPath(s,i,j,9,(1<<i)|(1<<j)))fstInsert(next,s);
    }
    clear(s,i,j);
   }
  }
  layer=next;
 }
}

// Load the generator first. This search excludes improving a given score on one support.
// The packed degree relaxation ignores interactions, so it only supplies an upper bound.
// Each outside vertex has an ambient contact mask s and a nonempty true spoke mask t.

function upperReplay(a,threshold){
 const n=a.length, all=(1<<n)-1, room=a.map(m=>8-pop(m));
 const matched=Array.from({length:n/2},(_,i)=>[2*i,2*i+1]);
 const strong=(i,j,k,l)=>i===k||i===l||j===k||j===l||!!((a[i]|a[j])&((1<<k)|(1<<l)));
 const edges=[];
 for(let i=0;i<n;i++)for(const j of each(a[i]))if(j>i&&matched.every(([k,l])=>strong(i,j,k,l)))edges.push([i,j]);
 const wide=edges.length>30, zero=wide?0n:0;
 const edgeBit = wide ? e => 1n<<BigInt(e) : e => 1<<e;
 function* wideEach(mask){
  let index=0;
  while(mask){if(mask&1n)yield index;mask>>=1n;index++;}
 }
 const edgeEach=wide?wideEach:each;
 const edgePop=wide?mask=>{let count=0;while(mask){mask&=mask-1n;count++;}return count;}:pop;
 const exists=edges.map(([i,j])=>edges.reduce((m,[k,l],e)=>strong(i,j,k,l)?m|edgeBit(e):m,zero));
 const allE=wide?(edgeBit(edges.length)-1n):(edgeBit(edges.length)-1), memo=new Map([[zero,0]]);
 function clique(mask){
  const known=memo.get(mask);if(known!==undefined)return known;
  let pick=-1,min=Infinity;
  for(const v of edgeEach(mask)){
   const d=edgePop(mask&exists[v]);
   if(d<min){pick=v;min=d;}
  }
  let best=edgePop(mask);
  if(min<best){const rem=mask^edgeBit(pick);best=Math.max(clique(rem),1+clique(rem&exists[pick]));}
  memo.set(mask,best);return best;
 }
 const oldBest=clique(allE);
 if(oldBest+matched.reduce((s,[i,j])=>s+Math.max(room[i],room[j],room[i]&&room[j]?2:0),0)<=threshold)return {searched:false};
 let forbidden=Array(n).fill(0), open=0;
 for(let i=0;i<n;i++)if(room[i]>0){
  open|=1<<i;
  for(let j=0;j<i;j++)if(room[j]>0&&path(a,i,j,8,(1<<i)|(1<<j))){forbidden[i]|=1<<j;forbidden[j]|=1<<i;}
 }
 const misses=[];
 for(let i=0;i<n;i++)misses.push(matched.filter(([u,v])=>i!==u&&i!==v&&!(a[i]&((1<<u)|(1<<v)))).map(([u,v])=>(1<<u)|(1<<v)));
 const types=[], usable=Array(n).fill(0);
 function maskTypes(s){
  let roots=0;
  for(const i of each(s))if(misses[i].every(m=>s&m))roots|=1<<i;
  for(let t=roots;t;t=(t-1)&roots){
   let e=allE;
   for(const i of each(t))for(const z of edgeEach(e)){
    const [u,v]=edges[z];
    if(!((a[i]|s)&((1<<u)|(1<<v))))e^=edgeBit(z);
   }
   for(const i of each(t))usable[i]|=t;
   const adjOld=Array.from(each(s)), rootOld=Array.from(each(t));
   types.push({s,t,e,adjOld,rootOld,w:rootOld.length});
  }
 }
 function masks(rem,s){
  if(s)maskTypes(s);
  if(pop(s)===8)return;
  while(rem){
   const bit=rem&-rem;rem^=bit;const i=31-Math.clz32(bit);
   masks(rem&~forbidden[i],s|bit);
  }
 }
 masks(open,0);
 
 const packedMasks=new Map();
 for(const p of types)packedMasks.set(p.s,Math.max(p.w,packedMasks.get(p.s)??0));
 let capMasks=[...packedMasks.entries()];
 capMasks=capMasks.filter(([s,w])=>!capMasks.some(([r,z])=>r!==s&&(r&s)===r&&z>=w));
 capMasks=capMasks.map(([s,w])=>[Array.from(each(s)),w]);
 const units=[1];
 for(let i=0;i<n;i++)units.push(units[i]*(room[i]+1));
 const packMemo=new Int8Array(units[n]);packMemo.fill(-1);packMemo[0]=0;
 const capMoves=capMasks.map(([v,w])=>[v,w,v.reduce((z,i)=>z+units[i],0)]);
 function pack(key){
  if(packMemo[key]>=0)return packMemo[key];
  let bound=0;
  for(const [v,w,cost] of capMoves)if(v.every(i=>room[i]>0)){
   for(const i of v)room[i]--;
   bound=Math.max(bound,w+pack(key-cost));
   for(const i of v)room[i]++;
  }
  packMemo[key]=bound;return bound;
 }

 const isDouble=(i,j)=>!!(usable[i]&(1<<j));
 let calls=0, best=threshold, certificate;
 const chosen=[], trueCounts=Array(n).fill(0);
 const adj=a.map(m=>Array.from(each(m)));
 const visited=Array(n*8).fill(false);
 function closes(x,y,steps){
  if(steps===1)return adj[x].includes(y);
  for(const z of adj[x])if(!visited[z]){
   visited[z]=true;
   const hit=closes(z,y,steps-1);
   visited[z]=false;
   if(hit)return true;
  }
  return false;
 }
 function dfs(start,e,w){
  const bound=clique(e);
  if(w+bound>best){
   best=w+bound;
   certificate={a:a.slice(),adj:adj.map(row=>row.slice()),chosen:chosen.map(({s,t})=>({s,t})),e,w};
  }
  let more=0;
  for(const [i,j] of matched){
   if(trueCounts[i]&&trueCounts[j])continue;
   if(trueCounts[i])more+=usable[i]?room[i]:0;
   else if(trueCounts[j])more+=usable[j]?room[j]:0;
   else more+=Math.max(usable[i]?room[i]:0,usable[j]?room[j]:0,isDouble(i,j)&&room[i]&&room[j]?2:0);
  }
  if(w+bound+more<=best)return;
  const desired=best-w-bound+1;
  if(pack(room.reduce((sum,d,u)=>sum+d*units[u],0))<desired)return;
  calls++;
  const cyclePairs=new Map();
  function distance8(x,y){
   if(adj.length<9)return false;
   const code=Math.min(x,y)*128+Math.max(x,y), cached=cyclePairs.get(code);
   if(cached!==undefined)return cached;
   visited[x]=visited[y]=true;
   const hit=closes(x,y,8);
   visited[x]=visited[y]=false;
   cyclePairs.set(code,hit);return hit;
  }
  for(let i=start;i<types.length;i++){
   const p=types[i];
   if(p.adjOld.some(u=>!room[u])||p.rootOld.some(u=>trueCounts[u^1]))continue;
   const outside=[];
   for(let h=0;h<chosen.length;h++){
    const q=chosen[h];
    let force=false;
    for(const u of p.rootOld)if(!(q.s&(1<<u))&&((q.t&~p.s)&~a[u])){force=true;break;}
    if(force){
     const v=n+h;outside.push(v);
     if(adj[v].length===8||p.adjOld.length+outside.length>8)break;
    }
   }
   if(p.adjOld.length+outside.length>8||outside.some(v=>adj[v].length===8))continue;
   const next=[...p.adjOld,...outside], v=adj.length;
   let bad=false;
   outer: for(let j=0;j<next.length;j++)for(let k=0;k<j;k++)if(distance8(next[k],next[j])){bad=true;break outer;}
   if(!bad){
    adj.push(next);for(const u of next)adj[u].push(v);
    chosen.push(p);for(const u of p.adjOld)room[u]--;for(const u of p.rootOld)trueCounts[u]++;
    dfs(i,e&p.e,w+p.w);
    chosen.pop();for(const u of p.adjOld)room[u]++;for(const u of p.rootOld)trueCounts[u]--;
    for(const u of next)adj[u].pop();adj.pop();
   }
  }
 }
 types.sort((p,q)=>q.w-p.w||pop(p.s)-pop(q.s)||p.t-q.t||p.s-q.s);
 dfs(0,allE,0);
 return {searched:true,calls,best,certificate};
}



function quickUpper(a,threshold){
 const n=a.length, all=(1<<n)-1, room=a.map(m=>8-pop(m));
 const matched=Array.from({length:n/2},(_,i)=>[2*i,2*i+1]);
 const strong=(i,j,k,l)=>i===k||i===l||j===k||j===l||!!((a[i]|a[j])&((1<<k)|(1<<l)));
 const edges=[];
 for(let i=0;i<n;i++)for(const j of each(a[i]))if(j>i&&matched.every(([k,l])=>strong(i,j,k,l)))edges.push([i,j]);
 const wide=edges.length>30, zero=wide?0n:0;
 const edgeBit = wide ? e => 1n<<BigInt(e) : e => 1<<e;
 function* wideEach(mask){
  let index=0;
  while(mask){if(mask&1n)yield index;mask>>=1n;index++;}
 }
 const edgeEach=wide?wideEach:each;
 const edgePop=wide?mask=>{let count=0;while(mask){mask&=mask-1n;count++;}return count;}:pop;
 const exists=edges.map(([i,j])=>edges.reduce((m,[k,l],e)=>strong(i,j,k,l)?m|edgeBit(e):m,zero));
 const allE=wide?(edgeBit(edges.length)-1n):(edgeBit(edges.length)-1), memo=new Map([[zero,0]]);
 function clique(mask){
  const known=memo.get(mask);if(known!==undefined)return known;
  let pick=-1,min=Infinity;
  for(const v of edgeEach(mask)){
   const d=edgePop(mask&exists[v]);
   if(d<min){pick=v;min=d;}
  }
  let best=edgePop(mask);
  if(min<best){const rem=mask^edgeBit(pick);best=Math.max(clique(rem),1+clique(rem&exists[pick]));}
  memo.set(mask,best);return best;
 }
 const oldBest=clique(allE);
 if(oldBest+matched.reduce((s,[i,j])=>s+Math.max(room[i],room[j],room[i]&&room[j]?2:0),0)<=threshold)return false;
 let forbidden=Array(n).fill(0), open=0;
 for(let i=0;i<n;i++)if(room[i]>0){
  open|=1<<i;
  for(let j=0;j<i;j++)if(room[j]>0&&path(a,i,j,8,(1<<i)|(1<<j))){forbidden[i]|=1<<j;forbidden[j]|=1<<i;}
 }
 const misses=[];
 for(let i=0;i<n;i++)misses.push(matched.filter(([u,v])=>i!==u&&i!==v&&!(a[i]&((1<<u)|(1<<v)))).map(([u,v])=>(1<<u)|(1<<v)));
 const types=[], usable=Array(n).fill(0);
 function maskTypes(s){
  let roots=0;
  for(const i of each(s))if(misses[i].every(m=>s&m))roots|=1<<i;
  if(roots){
   for(const i of each(roots))usable[i]|=roots;
   types.push({s,w:pop(roots)});
  }
 }
 function masks(rem,s){
  if(s)maskTypes(s);
  if(pop(s)===8)return;
  while(rem){
   const bit=rem&-rem;rem^=bit;const i=31-Math.clz32(bit);
   masks(rem&~forbidden[i],s|bit);
  }
 }
 masks(open,0);
 
 const lanes=matched.reduce((x,[i,j])=>x+Math.max(usable[i]?room[i]:0,
   usable[j]?room[j]:0,usable[i]&(1<<j)?2:0),0);
 if(oldBest+lanes<=threshold)return false;
 const packedMasks=new Map();
 for(const p of types)packedMasks.set(p.s,Math.max(p.w,packedMasks.get(p.s)??0));
 let capMasks=[...packedMasks.entries()];
 capMasks=capMasks.filter(([s,w])=>!capMasks.some(([r,z])=>r!==s&&(r&s)===r&&z>=w));
 capMasks=capMasks.map(([s,w])=>[Array.from(each(s)),w]);
 const units=[1];
 for(let i=0;i<n;i++)units.push(units[i]*(room[i]+1));
 const packMemo=new Map([[0,0]]);
 const capMoves=capMasks.map(([v,w])=>[v,w,v.reduce((z,i)=>z+units[i],0)]);
 function pack(key){
  if(packMemo.has(key))return packMemo.get(key);
  let bound=0;
  for(const [v,w,cost] of capMoves)if(v.every(i=>room[i]>0)){
   for(const i of v)room[i]--;
   bound=Math.max(bound,w+pack(key-cost));
   for(const i of v)room[i]++;
  }
  packMemo.set(key,bound);return bound;
 }

 return oldBest+pack(units[n]-1)>threshold;
}

const layers6=[236,1661,6478,16554,30481,42796,47522,42362,30500,17774,8304,3095,895,201,32,5];
const totals={6:248896,7:1675,8:5};
const expectedProjection=new Map([
 ["1366,1,1369,4,1381,16,2709,64,2581,320,2069,1344",7],
 ["1366,1,1369,4,1381,16,2709,64,2581,1344,2581,1344",15],
 ["1366,673,681,2052,673,1366,673,1366,673,1366,2721,1032",1215]
].map(([g,e])=>[g.split(',').map(Number),e]));
function isomorphism(a,b){return a.length===b.length&&fastIso(a,b,fastColors(a),fastColors(b));}
function hairy(k){
 const all=Array.from({length:k},(_,i)=>1<<(2*i)).reduce((a,b)=>a|b,0);
 return Array.from({length:2*k},(_,i)=>i%2?1<<(i^1):((all^(1<<i))|(1<<(i^1))));
}
let bank=[[2,1]];
for(let k=2;k<=9;k++){
 bank=genskeleton(k,bank);
 if(k<6)continue;
 if(k===9){if(bank.length)throw Error('size-nine scaffold exists');break;}
 let charts=0, skipped=0, layers=[], calls=0, hard=[];
 for(const layer of fastComplete(bank)){
  layers.push(layer.length);
  process.stderr.write('k '+k+' layer '+layers.length+' count '+layer.length+'\n');
  charts+=layer.length;
  for(const g of layer){
   if(k<=7&&isomorphism(g,hairy(k))){skipped++;continue;}
   if(!quickUpper(g,39))continue;
   const r=upperReplay(g,39);
   if(r.best>39)throw Error('Counterexample: '+g);
   if(r.calls){calls+=r.calls;hard.push({g,calls:r.calls});}
  }
 }
 if(charts!==totals[k]||skipped!==+(k<=7)||
    (k===6&&layers.join()!==layers6.join()))throw Error('wrong census '+[k,charts,skipped,layers]);
 if(k===6){
   if(hard.length!==expectedProjection.size)throw Error(JSON.stringify(hard));
   for(const [g,c] of expectedProjection)if(hard.filter(h=>isomorphism(g,h.g)).length!==1)
     throw Error('not independently reproduced: '+g);
 }else if(hard.length)throw Error('unexpected large matching expansions '+JSON.stringify(hard));
 console.log(JSON.stringify({k,scaffolds:bank.length,charts,skipped,layers,calls,hard}));
}
}
check();
