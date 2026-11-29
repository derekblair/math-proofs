"use strict";
const fs = require("node:fs");
// Generate ambient support graphs up to isomorphism preserving the specified matching.
// A graph is an array of neighbor masks. The matched partner of vertex i is i ^ 1.

const pop = x => {let k=0;while(x){x&=x-1;k++;}return k;};
const each = function*(x){while(x){const b=x&-x;x^=b;yield 31-Math.clz32(b);}};
function path(s,a,b,steps,seen){
 if(steps===1)return !!(s[a]&(1<<b));
 for(const v of each(s[a]&~seen))if(path(s,v,b,steps-1,seen|(1<<v)))return true;
 return false;
}
// Load the generator first. This search excludes improving a given score on one support.
// The packed degree relaxation ignores interactions, so it only supplies an upper bound.
// Each outside vertex has an ambient contact mask s and a nonempty true spoke mask t.

function auditCap9(a,threshold){
 const n=a.length, all=(1<<n)-1, room=a.map(m=>9-pop(m));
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
  if(pop(s)===9)return;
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

 const isDouble=(i,j)=>!!(usable[i]&(1<<j));
 let calls=0, best=threshold, certificate;
 const chosen=[], trueCounts=Array(n).fill(0);
 const adj=a.map(m=>Array.from(each(m)));
 const visited=Array(n*9).fill(false);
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
     if(adj[v].length===9||p.adjOld.length+outside.length>9)break;
    }
   }
   if(p.adjOld.length+outside.length>9||outside.some(v=>adj[v].length===9))continue;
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
const rows = fs.readFileSync(process.argv[2],"utf8").trim().split("\n").map(row => row.split(" ").map(Number));
const checked = [];
for (const [id, ...chart] of rows) {
  if (id === 0) continue; // Hairy K7 is handled by geometry.
  const r = auditCap9(chart,45);
  if (r.searched && (r.best !== 45 || r.calls !== 0)) throw new Error("Unclosed exception " + id);
  checked.push(id);
}
if (checked.join(",") !== "1,246,269,856,960") throw new Error("Mismatch in exceptional chart bank");
console.log(JSON.stringify({cap:9, checked, expanded:0}));
