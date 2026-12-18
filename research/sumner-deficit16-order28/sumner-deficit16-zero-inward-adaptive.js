// Exact weighted outward arm replay, grouped by retained positive children and leaf counts.
const M=typeof process==="undefined"?14:Number(process.argv[2]||14);
if(!Number.isInteger(M)||M<1||M>14)throw Error("Outward spend limit must be from 1 to 14");
const U=[0,1,2,4,6,8,10,15,17,19,20,22,23,24,26];
const R=[0,1,2,7,26,107,458,2058,9498,44947,216598,1059952,5251806,26297238,132856766];
const OUT=[1,1,3,10,39,160,702,3177,14830,70678,342860,1686486,8393681,42187148,213828802];
const B=Array.from({length:M+1},()=>[]);
const neg=Array.from({length:M},()=>new Map());
neg[0].set("0,0",{l:0,q:0,c:1});
const related=new Array(M+1).fill(0),center=[...related],arm=[...related],misses=[...related];
let id=0;
const reserve={b:1,l:1,d:0,pos:[],c:1,id:id++};
B[1].push(reserve);
function choose(n,k){
 let product=1;
 for(let j=1;j<=k;j++)product=product*(n+j-1)/j;
 if(!Number.isSafeInteger(product))throw Error("Non-integer or oversized binomial");
 return product;
}
function extendNeg(b,bin){
 const counts=new Map();
 for(const p of bin)counts.set(p.l,(counts.get(p.l)||0)+p.c);
 for(const [l,c] of counts){
  for(let mass=M-1;mass>=b;mass--){
   for(let k=1;k*b<=mass;k++)for(const t of neg[mass-k*b].values()){
    const L=t.l+k*l,Q=Math.min(2,t.q+k), key=L+","+Q;
    const n=t.c*choose(c,k);
    const prev=neg[mass].get(key);
    if(prev)prev.c+=n;
    else neg[mass].set(key,{l:L,q:Q,c:n});
   }
  }
 }
}
function positiveForests(rem,recv,selected=[],min=1,start=0,weight=1,L=0){
 if(rem===0){recv(selected,weight,L);return;}
 for(let b=min;b<=rem;b++)for(let i=b===min?start:0;i<B[b].length;i++){
  const node=B[b][i],max=Math.floor(rem/b);
  for(let k=1;k<=max;k++){
   selected.push(node);
   positiveForests(rem-k*b,recv,selected,b,i+1,weight*choose(node.c,k),L+k*node.l);
  }
  selected.length-=max;
 }
}
function surplus(b,leaves){
 let u=U[b];
 if(b>=3){
  if(leaves===2)u=b+Number([3,5,7].includes(b));
  else{
   u=Math.min(u,Math.ceil(1.5*(b+leaves)-2),4*b-2*leaves-4);
   if(leaves===3&&b>=5)u=Math.min(u,b+1);
   if(leaves>=b-2)u=Math.min(u,2*b-2);
  }
 }
 return u-b;
}

const smallSeats=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26];
const topWidth=Number((typeof process==="undefined"?[]:process.argv.slice(2)).find(x=>x.startsWith("--width="))?.slice(8)||6);
const retained=[];
const emitGroups=typeof process!=="undefined"&&process.argv.includes("--sole");
const coresByWidth={}, blockCache=new Map(), strengthened={center:0,arm:0,core:0,widths:{},rootedGroups:0,residualGroups:0};
function improvedDelta(N){
 let d=Math.min(N.d,smallSeats[N.b]-N.b);
 if(N.b>=4&&N.l===N.b-1){
  if(N.pos.length>0&&N.pos.every(x=>x.b===1)&&N.pos.length<N.b-1)d=Math.min(d,N.b-3);
  
 }
 if(N.b>=4&&N.l===N.b-2&&N.pos.length===1&&N.pos[0].b===N.b-1&&N.pos[0].l===N.b-2&&N.pos[0].pos.length>0)d=Math.min(d,N.b-3);
 return d;
}
for(let h=3;h<=topWidth;h++){
 const bit=Array.from({length:h},()=>new Int16Array(h)), terms=[];
 for(let i=0;i<h;i++)for(let j=i+1;j<h;j++){
  const b=1<<terms.length;
  bit[i][j]=b;bit[j][i]=-b;terms.push([i,j,b]);
 }
 function arc(mask,i,j){
  if(i===j)return false;
  const v=bit[i][j];return v>0?Boolean(mask&v):!Boolean(mask&-v);
 }
 const family=[];
 for(let x=0;x<1<<terms.length;x++){
  let ok=true,base=0;
  for(let i=0;i<h-1;i++)if(!(x&bit[i][i+1])){ok=false;break;}
  if(!ok)continue;
  for(const [, ,b] of terms)base+=Number(Boolean(x&b));
  const inMask=terms.reduce((a,[i,j,b])=>{
   if(x&b)a[j]|=1<<i;else a[i]|=1<<j;return a;
  },new Uint8Array(h));
  const dp=new Uint8Array(1<<h);
  for(let S=1;S<dp.length;S++){
   let best=0;
   for(let q=S;q;q&=q-1){
    const lb=q&-q,v=31-Math.clz32(lb),rest=S^lb;
    let cnt=0;
    for(let r=inMask[v]&rest;r;r&=r-1)cnt++;
    best=Math.max(best,dp[rest]+cnt);
   }
   dp[S]=best;
  }
  if(dp.at(-1)!==base)continue;
  const arcs=Array.from({length:h},(_,i)=>Array.from({length:h},(_,j)=>arc(x,i,j)));
  const offsets=arcs.map((r,i)=>2*r.slice(i+1).filter(Boolean).length-(h-1-i));
  family.push({arcs,offsets});
 }
 if(family.length!==[0,1,1,2,4,17,108][h])throw Error("Median pattern inventory at "+h);
 const perms=[];
 function order(used,row){
  if(row.length===h){perms.push(row.slice());return;}
  for(let u=1;u<h;u++)if(!(used>>u&1)){row.push(u);order(used|1<<u,row);row.pop();}
 }
 order(1,[0]);
 coresByWidth[h]={family,perms,placements:new Map()};
}
function patternCoverage(h,parents,jobs){
 const k=parents.length-1;
 const N=jobs.reduce((a,[x])=>a+x.b,0);
 const bound=2*N-1+(2*k-h+1);
 const d=jobs.map(([n,p])=>[p,n.b,improvedDelta(n)]);
 const coreKey=parents.join(",");
 const key=h+"/"+coreKey+"/"+d.map(t=>t.join(",")).sort().join("|");
 const cached=blockCache.get(key);
 if(cached!==undefined)return cached;
 const C=coresByWidth[h];let positions=C.placements.get(coreKey);
 if(!positions){
  const permutations=[...new Map(C.perms.map(p=>{const q=p.slice(0,k+1);return [q.join(","),q];})).values()];
  positions=C.family.map(({arcs})=>permutations.filter(q=>parents.every((p,i)=>i===0||arcs[q[p]][q[i]])));
  C.placements.set(coreKey,positions);
 }
 let mask=0n;
 for(const [m,{offsets}] of C.family.entries()){
  for(const P of positions[m]){
   const queue=d.map(([p,b,delta])=>[b,2*delta+offsets[P[p]]]).sort((a,b)=>b[1]-a[1]);
   let acc=0,ok=true;
   for(const [size,off] of queue){
    acc+=size;
    if(2*acc+off-1>bound){ok=false;break;}
   }
   if(ok){mask|=1n<<BigInt(m);break;}
  }
 }
 if(blockCache.size>300000)blockCache.clear();
 blockCache.set(key,mask);
 return mask;
}
function branchCore(forest){
 const parents=[-1], covered={}, used={};
 let result=0;
 for(let h=3;h<=topWidth;h++){covered[h]=new Map();used[h]=(1n<<BigInt(coresByWidth[h].family.length))-1n;}
 const visited=new Set();
 function extend(pending,picked){
  const k=parents.length-1;
  if(k>=1){
   const state=picked.slice().sort().join(";");
   if(visited.has(state))return;
   visited.add(state);
   const right=[[reserve,0],...pending.map(x=>[x.node,x.parent])],N=right.reduce((a,[n])=>a+n.b,0);
   for(let h=Math.max(3,k+1);h<=Math.min(topWidth,2*k+1);h++){
    let max=0;
    for(let b=1;b<=14-k;b++)max=Math.max(max,smallSeats[b]-b+Math.ceil((h-1)/2));
    if(max>12)continue;
    const K=2*k-h+1;
    const key=N+","+K; // k varies with core size, so identical N alone is insufficient.
    const prior=covered[h].get(key)||0n;
    const hit=prior|patternCoverage(h,parents,right);
    if(hit===used[h]){result=h;return;}
    covered[h].set(key,hit);
   }
  }
  if(k>=topWidth-1)return;
  const seen=new Set();
  for(const [i,x] of pending.entries()){
   const dup=x.parent+","+x.node.id;
   if(seen.has(dup))continue;
   seen.add(dup);
   const next=pending.filter((_,j)=>j!==i);
   next.push(...x.node.pos.map((child,z)=>({node:child,parent:k+1,tag:x.tag+"."+z})));
   parents.push(x.parent);picked.push(x.tag);
   extend(next,picked);
   parents.pop();picked.pop();
   if(result)return;
  }
 }
 extend(forest.map((n,i)=>({node:n,parent:0,tag:String(i)})),[]);
 return result;
}
function queue(jobs,N,finer=false){
 let prefix=0;
 const delta=(N)=>finer?improvedDelta(N):N.d;
 for(const j of jobs.slice().sort((a,b)=>(2*delta(b[0])-b[1])-(2*delta(a[0])-a[1]))){
  prefix+=j[0].b;
  if(2*prefix+2*delta(j[0])-j[1]>2*N)return false;
 }
 return true;
}
function follow(N,i,jobs,finer=false){
 const k=jobs.length;
 for(const child of N.pos)jobs.push([child,i]);
 const right=jobs.reduce((s,j)=>s+j[0].b,0);
 if(queue(jobs,right,finer)){jobs.length=k;return true;}
 const preceding=jobs.slice(0,k);
 for(let j=0;j<N.pos.length;j++){
  if(j&&N.pos[j]===N.pos[j-1])continue;
  const rest=preceding.concat(N.pos.flatMap((x,l)=>j===l?[]:[[x,i]]));
  if(follow(N.pos[j],i+1,rest,finer)){jobs.length=k;return true;}
 }
 jobs.length=k;
 return false;
}
function classify(t,forest,count){
 related[t]+=count;
 const jobs=[[reserve,0],...forest.map(x=>[x,0])];
 if(queue(jobs,t+1)){center[t]+=count;return;}
 for(let j=1;j<jobs.length;j++){
  if(j>1&&jobs[j][0]===jobs[j-1][0])continue;
  if(follow(jobs[j][0],1,jobs.filter((_,i)=>i!==j))){arm[t]+=count;return;}
 }
 misses[t]+=count;
 if(t!==14)return;
 strengthened.rootedGroups++;
 if(queue(jobs,t+1,true)){strengthened.center+=count;return;}
 for(let j=1;j<jobs.length;j++){
  if(j>1&&jobs[j][0]===jobs[j-1][0])continue;
  if(follow(jobs[j][0],1,jobs.filter((_,i)=>i!==j),true)){strengthened.arm+=count;return;}
 }
 const h=branchCore(forest);
 if(h){strengthened.core+=count;strengthened.widths[h]=(strengthened.widths[h]||0)+count;}
 else {
  strengthened.residualGroups++;
  if(typeof receiver!=="undefined"||(emitGroups&&forest.length===1&&forest[0].b===14))retained.push({forest:forest.slice(),count});
 }
}
extendNeg(1,B[1]);
for(let b=2;b<=M;b++){
 const result=[];
 let total=0;
 for(let sum=0;sum<b;sum++)positiveForests(sum,(nodes,weight,L)=>{
  const signatures=new Map();
  for(const t of neg[b-1-sum].values()){
   const leaves=L+t.l;
   const d=surplus(b,leaves+Number(t.q+nodes.length===1));
   const key=leaves+","+d;
   const prev=signatures.get(key),count=t.c*weight;
   if(prev)prev.c+=count;
   else signatures.set(key,{b,l:leaves,d,pos:nodes.slice(),c:count,id:id++});
  }
  for(const p of signatures.values()){total+=p.c;if(b===M)classify(M,[p],p.c);else result.push(p);}
 });
 if(total!==R[b])throw Error("Rooted weight disagreement at "+b+" "+total);
 B[b]=result;
 if(b<M)extendNeg(b,result);
}
for(let t=0;t<=M;t++){
 positiveForests(t,(forest,count)=>classify(t,forest,count));
 if(related[t]!==OUT[t])throw Error("Outward weight disagreement at "+t+" "+related[t]);
}
const report=JSON.stringify({bins:B.map(x=>x.length),related,center,arm,misses,strengthened,still:misses[14]-strengthened.center-strengthened.arm-strengthened.core});
if(emitGroups){console.error(report);console.log(JSON.stringify(retained.filter(x=>x.forest.length===1&&x.forest[0].b===14)));}
else console.log(report);
if(typeof receiver!=="undefined")receiver(retained);