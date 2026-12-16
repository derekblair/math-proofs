"use strict";

const V=Array.from({length:9},(_,i)=>i);
const E=V.flatMap(a=>V.filter(b=>b>a&&Math.floor(a/3)!==Math.floor(b/3)).map(b=>[a,b]));
const ALL=(1<<27)-1;
const bit=i=>1<<i;
const lower=n=>31-Math.clz32(n&-n);
function indices(n){const a=[];for(;n;n&=n-1)a.push(lower(n));return a;}
function count(n){let v=0;for(;n;n&=n-1)v++;return v;}
const num=new Map(E.map(([a,b],i)=>[9*a+b,i]));
const perm3=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const action=[];
for(const pg of perm3)for(const p of perm3)for(const q of perm3)for(const r of perm3){
 const ps=[p,q,r];
 const map=V.map(v=>3*pg[Math.floor(v/3)]+ps[Math.floor(v/3)][v%3]);
 action.push(E.map(([a,b])=>bit(num.get(9*Math.min(map[a],map[b])+Math.max(map[a],map[b])))));
}
if(action.length!==1296)throw Error("incorrect wreath group");
const endpoints=E.map(([a,b])=>bit(a)|bit(b));
const concentrated=new Set([0,1,2].map(k=>{
 const mask=V.filter(z=>Math.floor(z/3)!==k).reduce((m,z)=>m|bit(z),0);
 return E.reduce((m,e,i)=>(endpoints[i]&mask)===endpoints[i]?m|bit(i):m,0);
}));
function rectangles(P, details = null) {
 const nodes=P.map(i=>endpoints[i]), degree=V.map(()=>0);
 for(const p of P)for(const v of E[p])degree[v]++;
 if(degree.some(x=>x>3))return -1;
 const rows=[], cover=new Map();
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)if(!(nodes[a]&nodes[b]))
  for(let c=b+1;c<9;c++)if(!((nodes[a]|nodes[b])&nodes[c])){
   const mask=bit(a)|bit(b)|bit(c);
   rows.push(mask);cover.set(mask,[a,b,c]);
  }
 let result=0;
 for(const m of rows)if(m&1){
  const rem=511^m, f=rem&-rem, a=cover.get(m);
  for(const s of rows)if((s&rem)===s&&(s&f)){
   const b=cover.get(s),c=cover.get(rem^s);
   if(!c)continue;
   for(const u of perm3){
    const colors=a.map((x,j)=>nodes[x]|nodes[b[u[j]]]);
    if(a.some((x,j)=>nodes[x]&nodes[b[u[j]]]))continue;
    for(const v of perm3)if(c.every((_,j)=>!(nodes[c[v[j]]]&colors[j]))){
     result++;
     if(details){
       const rows=[a,b,c].map(s=>s.reduce((m,k)=>m|bit(P[k]),0));
       const cols=a.map((k,j)=>bit(P[k])|bit(P[b[u[j]]])|bit(P[c[v[j]]]));
       details.push([rows.sort((a,b)=>a-b),cols.sort((a,b)=>a-b)]);
     }
    }
   }
  }
 }
 return result;
}

const visited=new Uint8Array(1<<24), allowed=new Uint8Array(1<<24);
const get=(a,i)=>Boolean(a[i>>>3]&(1<<(i&7)));
const set=(a,i)=>{a[i>>>3]|=1<<(i&7);};

const size=1<<21, lookupMask=size-1;
const keys=new Uint32Array(size), ids=new Uint16Array(size), transports=new Uint16Array(size);
function locate(mask){
 let p=(Math.imul(mask,0x9e3779b1)>>>11)&lookupMask;
 while(keys[p]&&keys[p]!==mask)p=(p+1)&lookupMask;
 return p;
}
function image(x,g) {let y=0;for(;x;x&=x-1)y|=g[lower(x)];return y;}
const inv=action.map(g=>{
 const h=Array(27);
 g.forEach((b,i)=>h[lower(b)]=bit(i));
 return h;
});

const reps=[], histogram={};
let shapes=0,lab=0,deg=0,good=0,forbidden=0;
for(let x=(1<<9)-1;x<=ALL;){
 if(!get(visited,x)){
  shapes++;
  const P=indices(x),n=rectangles(P);
  const keep=n>0&&!concentrated.has(x);
  const orbit=new Map(), stab=[];
  for(let i=0;i<action.length;i++){
   let y=0;
   for(const u of P)y|=action[i][u];
   if(!orbit.has(y))orbit.set(y,i);
   if(y===x)stab.push(action[i]);
  }
  for(const [y,t] of orbit){
   set(visited,y);
   if(keep){
    set(allowed,y);
    const p=locate(y); keys[p]=y;ids[p]=reps.length;transports[p]=t;
   }
  }
  lab+=orbit.size;
  if(n>=0)deg+=orbit.size;
  if(n>0&&concentrated.has(x))forbidden+=orbit.size;
  if(keep){
   reps.push({x,orbit:orbit.size,n,stab});
   good+=orbit.size;
   histogram[n]=(histogram[n]||0)+orbit.size;
  }
 }
 const a=x&-x,b=x+a;
 x=b|((((b^x)>>>2)/a)|0);
}
if(lab!==4686825||forbidden!==3)throw Error("incorrect packet coverage");


function pairKey(a,b){return a.join(",")+":"+b.join(",");}
function fullOrbits(P,Q,R,first,allSlots) {
 const packets=[P,Q,R], stab=first.stab, group=[];
 for(const [i,slot] of allSlots.entries()){
  if(ids[slot]!==ids[allSlots[0]])continue;
  const transporter=action[transports[slot]];
  for(const h of stab){
   const g=h.map(t=>transporter[lower(t)]);
   const target=packets.map(p=>packets.indexOf(image(p,g)));
   if(target.some(j=>j<0))continue;
   if(target[0]!==i)throw Error("incorrect packet stabilizer");
   group.push({g,target});
  }
 }
 const factors=allSlots.map(p=>reps[ids[p]].n);
 const raw=factors.reduce((a,b)=>a*b,1);
 if(group.length===1){
  if(raw%4)throw Error("bad transpose count");
  return {n:raw/4,automorphism:1};
 }
 if(!group.length)throw Error("missing identity");
 const data=allSlots.map(p=>{
  const record=reps[ids[p]];
  const g=action[transports[p]];
  return record.details.map(t=>t.map(row=>row.map(m=>image(m,g)).sort((a,b)=>a-b)));
 });
 let total=0;
 for(const {g,target} of group){
  const cycles=[],seen=new Set();
  for(let k=0;k<3;k++)if(!seen.has(k)){
   let i=k;const c=[];
   do{seen.add(i);c.push(i);i=target[i];}while(i!==k);
   cycles.push(c);
  }
  const fixed=cycles.map(c=>{
   const result=[0,0];
   for(const [U,V] of data[c[0]]){
    let a=U,b=V;
    for(const _ of c){
     a=a.map(x=>image(x,g)).sort((x,y)=>x-y);
     b=b.map(x=>image(x,g)).sort((x,y)=>x-y);
    }
    const k=pairKey(U,V);
    result[0]+=Number(k===pairKey(a,b));
    result[1]+=Number(k===pairKey(b,a));
   }
   return result;
  });
  for(const s of [0,3,5,6]){
   let n=1;
   cycles.forEach((C,j)=>{
    const parity=C.reduce((x,y)=>x^(s>>y&1),0);
    n*=fixed[j][parity];
   });
   total+=n;
  }
 }
 if(total%(4*group.length))throw Error("Burnside numerator indivisible");
 return {n:total/(4*group.length),automorphism:group.length};
}

let anchored=0, weighted=0, orbitCount=0, chartCount=0, fullCount=0;
const autCounts={}, inventory={};
let example=null;

for(const v of reps){v.details=[];if(rectangles(indices(v.x),v.details)!==v.n)throw Error("rectangle catalogue");}
for(const [i,{x,orbit,n,stab}] of reps.entries()){
 const rem=ALL^x, edge=rem&-rem, A=indices(rem^edge).map(bit);
 if(orbit*stab.length!==1296)throw Error("bad orbit size");
 function normalBelow(mask1,mask2,bound){
  return stab.some(g=>Math.min(image(mask1,g),image(mask2,g))<bound);
 }
 let local=0,localWeight=0,canonical=0;
 function add(j,k,mask){
  if(!k){
   const q=mask,r=rem^q;
   if(!get(allowed,q)||!get(allowed,r))return;
   const p1=locate(q),p2=locate(r),a=ids[p1],b=ids[p2];
   if(keys[p1]!==q||keys[p2]!==r)throw Error("missing transport");
   local++; localWeight+=n*reps[a].n*reps[b].n;
   if(a<i||b<i)return;
   const baseline=Math.min(q,r);
   if(normalBelow(q,r,baseline))return;
   if(a===i){
    const g=inv[transports[p1]];
    if(image(q,g)!==x)throw Error("bad transporter");
    if(normalBelow(image(x,g),image(r,g),baseline))return;
   }
   if(b===i){
    const g=inv[transports[p2]];
    if(image(r,g)!==x)throw Error("bad transporter");
    if(normalBelow(image(x,g),image(q,g),baseline))return;
   }
   canonical++;
   const chart=fullOrbits(x,q,r,reps[i],[locate(x),p1,p2]);
   fullCount+=chart.n;
   const row=inventory[chart.automorphism]??={packets:0,charts:0,literal:0,orbitWeighted:0,max:0};
   row.packets++;row.charts+=chart.n;
   row.literal+=n*reps[a].n*reps[b].n;
   row.orbitWeighted+=1296/chart.automorphism;
   row.max=Math.max(row.max,chart.n);
   if(chart.automorphism===3 || chart.automorphism===4)
    console.log(JSON.stringify({packet:[x,q,r],...chart,literal:n*reps[a].n*reps[b].n}));
   if(!example&&chart.automorphism>20)example={packets:[x,q,r],...chart};
   autCounts[chart.automorphism]=(autCounts[chart.automorphism]||0)+1;
   return;
  }
  for(let t=j;t<=A.length-k;t++)add(t+1,k-1,mask|A[t]);
 }
 add(0,8,edge);
 anchored+=orbit*local;weighted+=orbit*localWeight;
 orbitCount+=canonical;chartCount+=Number(canonical>0);
}
if(anchored%3||weighted%3||!Number.isSafeInteger(weighted))throw Error("bad unordered count");
const result={shapes,lab,deg,good,forbidden,representatives:reps.length,histogram,
 anchored,labelledPartitions:anchored/3,weighted:weighted/3,orbitCount,chartCount,fullCount,autCounts,inventory};

function cellChoices(P) {
 const p=indices(P), used=[];
 const normal=new Map();
 function candidate(i,usedMask){
  if(i===9){
   const rows=[0,1,2].map(a=>used.slice(3*a,3*a+3).reduce((m,j)=>m|bit(j),0)).sort((a,b)=>a-b);
   const cols=[0,1,2].map(a=>[used[a],used[a+3],used[a+6]].reduce((m,j)=>m|bit(j),0)).sort((a,b)=>a-b);
   normal.set(pairKey(rows,cols),[rows,cols]);return;
  }
  for(let z=0;z<9;z++)if(!(usedMask>>z&1)){
   if(used.some((u,j)=>(Math.floor(i/3)===Math.floor(j/3)||i%3===j%3)&&!!(endpoints[u]&endpoints[p[z]])))
    continue;
   used.push(p[z]);candidate(i+1,usedMask|bit(z));used.pop();
  }
 }
 candidate(0,0);
 return [...normal.values()];
}
for(const k of Object.keys(histogram).map(Number)){
 const v=reps.find(r=>r.n===k);
 if(cellChoices(v.x).length!==k)throw Error("direct cell search mismatch");
}
const {packets}=example, raw=packets.map(cellChoices);
const stabilizer=action.map(g=>[g,packets.map(p=>packets.indexOf(image(p,g)))]).filter(([,s])=>s.every(n=>n>=0));
const canonical=new Set();
let literal=0;
for(const U of raw[0])for(const V of raw[1])for(const W of raw[2]){
 const C=[U,V,W];let best;
 for(const [g,target] of stabilizer)for(const flip of [0,3,5,6]){
  const obj=Array(3);
  for(let i=0;i<3;i++){
   const [a,b]=C[i].map(r=>r.map(p=>image(p,g)).sort((x,y)=>x-y));
   obj[target[i]]=flip>>i&1?pairKey(b,a):pairKey(a,b);
  }
  const key=obj.join(";");
  if(best===undefined||key<best)best=key;
 }
 canonical.add(best);literal++;
}
if(stabilizer.length!==example.automorphism||canonical.size!==example.n)throw Error("explicit orbit mismatch");

if(result.shapes!==4591||result.deg!==2010198||result.good!==712332||
 result.representatives!==695||result.labelledPartitions!==291623022||
 result.weighted!==16463563344||result.orbitCount!==226694||result.fullCount!==3177800||
 literal!==8||canonical.size!==2)throw Error("unexpected census");
console.log(JSON.stringify({result,example,literal,directOrbits:canonical.size},null,2));
