"use strict";
const degreeCap = Number(process.argv[2]);
if (![4,5].includes(degreeCap)) throw Error("usage: node replay.js 4|5");
function check(){
// Generate ambient support graphs up to isomorphism preserving the specified matching.
// A graph is an array of neighbor masks. The matched partner of vertex i is i ^ 1.

const pop = x => {let k=0;while(x){x&=x-1;k++;}return k;};
const each = function*(x){while(x){const b=x&-x;x^=b;yield 31-Math.clz32(b);}};
function path(s,a,b,steps,seen){
 if(steps===1)return !!(s[a]&(1<<b));
 for(const v of each(s[a]&~seen))if(path(s,v,b,steps-1,seen|(1<<v)))return true;
 return false;
}
function clear(s,a,b){s[a]^=1<<b;s[b]^=1<<a;}
function flat(d){return [...d.values()].flat().map(x=>x.s);}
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
function nextC12(k,old,cap){
 const d=new Map();
 for(const base of old){
  const a=2*k-2,b=a+1,s=[...base,1<<b,1<<a];
  function visit(i){
   if(i===a){fstInsert(d,s);return;}
   for(const x of [i,i+1])if(pop(s[x])<cap)for(const y of [a,b]){
    if(pop(s[y])>=cap)continue;
    if(s.length>=12 && fastPath(s,x,y,11,(1<<x)|(1<<y)))continue;
    s[x]|=1<<y;s[y]|=1<<x;visit(i+2);clear(s,x,y);
   }
  }
  visit(0);
 }
 return flat(d);
}

function* completeC12(bank,cap){
 let layer=new Map();
 for(const s of bank)fstInsert(layer,s);
 while(layer.size){
  const current=flat(layer);yield current;
  const next=new Map(), attempted=new Set();
  for(const s of current){
   const open=s.map(x=>pop(x)<cap);
   for(let i=0;i<s.length;i++)if(open[i])for(let j=i+1;j<s.length;j++){
    if(!open[j]||s[i]&(1<<j))continue;
    s[i]|=1<<j;s[j]|=1<<i;
    const key=String.fromCharCode(...s);
    if(!attempted.has(key)){
     attempted.add(key);
     if(s.length<12||!fastPath(s,i,j,11,(1<<i)|(1<<j)))fstInsert(next,s);
    }
    clear(s,i,j);
   }
  }
  layer=next;
 }
}


function quickStock(a,cap,target){
 const n=a.length, room=a.map(m=>cap-pop(m));
 const pairs=Array.from({length:n/2},(_,i)=>3<<(2*i));
 const misses=a.map((m,i)=>pairs.filter(p=>!(p&(m|1<<i))).reduce((z,p)=>z|p,0));
 let eligible=0;
 for(let i=0;i<n;i++)for(const j of each(a[i])){
  if(j>i&&pairs.every(p=>p&((1<<i)|(1<<j)|a[i]|a[j])))eligible++;
 }
 let crude=0, open=0;
 for(let i=0;i<n;i++){
  if(room[i])open|=1<<i;
  if(i%2===0)crude+=Math.max(room[i],room[i+1],room[i]&&room[i+1]?2:0);
 }
 if(eligible+crude<=target)return eligible+crude;
 const known=Array(n).fill(0), forbidden=Array(n).fill(0);
 function accepts(i, contacts){
  if(forbidden[i]&contacts)return false;
  for(const j of each(contacts&~known[i])){
   known[i]|=1<<j;known[j]|=1<<i;
   if(fastPath(a,i,j,10,(1<<i)|(1<<j))){
    forbidden[i]|=1<<j;forbidden[j]|=1<<i;
    return false;
   }
  }
  return true;
 }
 function cover(needed, spare, contacts){
  if(!needed)return true;
  if(!spare)return false;
  const first=needed&-needed;
  const i=31-Math.clz32(first), mask=3<<(i&~1);
  for(const x of each(open&mask))if(accepts(x,contacts)){
   if(cover(needed&~mask,spare-1,contacts|(1<<x)))return true;
  }
  return false;
 }
 let spokes=0;
 for(let x=0;x<n;x+=2){
  const y=x+1;
  const left=room[x]&&cover(misses[x],cap-1,1<<x)?room[x]:0;
  const right=room[y]&&cover(misses[y],cap-1,1<<y)?room[y]:0;
  const twice=left&&right&&Math.max(left,right)<2&&accepts(x,1<<y)&&cover(misses[x]|misses[y],cap-2,3<<x);
  spokes+=Math.max(left,right,twice?2:0);
 }
 return eligible+spokes;
}

// Load the generator first. This search excludes improving a given score on one support.
// The packed degree relaxation ignores interactions, so it only supplies an upper bound.
// Each outside vertex has an ambient contact mask s and a nonempty true spoke mask t.

function auditC12Five(a,threshold){
 const n=a.length, all=(1<<n)-1, room=a.map(m=>degreeCap-pop(m));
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
  for(let j=0;j<i;j++)if(room[j]>0&&path(a,i,j,10,(1<<i)|(1<<j))){forbidden[i]|=1<<j;forbidden[j]|=1<<i;}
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
  if(pop(s)===degreeCap)return;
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
 const visited=Array(n*degreeCap).fill(false);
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
   if(adj.length<11)return false;
   const code=Math.min(x,y)*128+Math.max(x,y), cached=cyclePairs.get(code);
   if(cached!==undefined)return cached;
   visited[x]=visited[y]=true;
   const hit=closes(x,y,10);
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
     if(adj[v].length===degreeCap||p.adjOld.length+outside.length>degreeCap)break;
    }
   }
   if(p.adjOld.length+outside.length>degreeCap||outside.some(v=>adj[v].length===degreeCap))continue;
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


const limits = {4:20, 5:27, 6:33};
const capLimit = limits[degreeCap];
let bank = [[2,1]];
const counts = [1], results=[];
for (let k=2; k<=degreeCap*2; k++) {
  bank=nextC12(k,bank,degreeCap);
  counts.push(bank.length);
  if (!bank.length) break;
  if (k<=Math.min(degreeCap,5)) continue;
  let count=0, candidate=0, projection=0;
  const layers=[];
  for (const layer of completeC12(bank,degreeCap)) {
    layers.push(layer.length);
    for (const support of layer) {
      count++;
      const stock=quickStock(support,degreeCap,capLimit);
      if (stock<=capLimit) continue;
      candidate++;
      const r=auditC12Five(support,capLimit);
      if (r.best>capLimit) throw new Error("Found better graph at matching size "+k);
      projection+=r.calls??0;
    }
  }
  results.push({matching:k,count,candidate,projection,layers});
}
return {counts,results};

}
const result=check();
const expected=degreeCap===4?{counts:[1,1,4,19,179,2,0],charts:[14234,2]}:{counts:[1,1,4,19,360,2699,0],charts:[62410]};
if (result.results.map(x=>x.count).join()!=expected.charts.join() || result.counts.join()!==expected.counts.join()) throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
