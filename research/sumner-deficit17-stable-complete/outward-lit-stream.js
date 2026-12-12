// Outward-only arm replay. Argument controls maximum outward excess (default eleven).
const max=13;
const universal=[0,1,2,4,6,8,10,15,18,20,21,22,23,24,24];
const exact17=[0,1,2,4,6,8,10,12,14,16,18,20,22,24];
let mode17=false;

const catalogue=Array.from({length:max},()=>[]);
const count=new Array(max+1).fill(0),center=[...count],arm=[...count],residual=[...count];
const totalRooted=[0,1,2,7,26,107,458,2058,9498,44947,216598,1059952,5251806,26297238];
const totalOut=[1,1,3,10,39,160,702,3177,14830,70678,342860,1686486,8393681,42187148];
const fork=[];
function create(children){
 let size=1,attachedLeaves=0;
 for(const edge of children){size+=edge.node.size;attachedLeaves+=edge.node.attachedLeaves;}
 attachedLeaves||=1;
 const leaves=attachedLeaves+Number(children.length===1);
 const boundWith=U=>{
 let bound=U[size];
 if(size>=3){
  if(leaves===2)bound=size+Number([3,5,7].includes(size)); // Conservative for these three whole path orders.
  else{
   bound=Math.min(bound,Math.ceil(1.5*(size+leaves)-2),4*size-2*leaves-4);
   if(leaves===3&&size>=5)bound=Math.min(bound,size+1);
   if(leaves>=size-2)bound=Math.min(bound,2*size-2);
  }
 }
 return bound-size;};
 return {size,attachedLeaves,delta:boundWith(universal),d17:boundWith(exact17),children};
}
const single=create([]);
const rootedCode=new WeakMap();
function code(N){
 let s=rootedCode.get(N);
 if(s!==undefined)return s;
 s='('+N.children.map(e=>(e.out?'+':'-')+code(e.node)).sort().join('')+')';
 if(N.size<=9)rootedCode.set(N,s);
 return s;
}
const baseMiss=new Array(max+1).fill(0), emitted=new Array(max+1).fill(0);

const edgeCatalogue=Array.from({length:max},()=>[]);
function forests(total,signed,receive,picked=[],smallest=1,start=0){
 if(!total){receive(picked);return;}
 for(let b=smallest;b<=total;b++){
  const bin=signed?edgeCatalogue[b]:catalogue[b];
  if(!bin)continue;
  for(let i=b===smallest?start:0;i<bin.length;i++){
   picked.push(bin[i]);
   forests(total-b,signed,receive,picked,b,i);
   picked.pop();
  }
 }
}
for(let b=1;b<=11;b++){
 forests(b-1,true,choices=>catalogue[b].push(create(choices.slice())));
 for(const node of catalogue[b])edgeCatalogue[b].push({node,out:false},{node,out:true});
 if(catalogue[b].length!==totalRooted[b])throw Error("Rooted inventory mismatch "+b);
}

const memo=new WeakMap();
function spineDelta(node){
 const known=memo.get(node);
 if(known!==undefined)return known;
 const original=node.delta;
 if(!original)return 0;
 const adj=[];
 function build(N){
  const v=adj.length;adj.push([]);
  for(const e of N.children){
   const j=build(e.node);
   adj[v].push([j,e.out]);adj[j].push([v,!e.out]);
  }
  return v;
 }
 build(node);
 function component(start,parent){
  let n=0,l=0,starBalance=null,anti=true;
  function visit(v,p){
   const degree=adj[v].length-Number(v===start), edges=adj[v].filter(e=>e[0]!==p);
   const signs=v===start?edges:adj[v];
   if(degree===2&&signs[0][1]!==signs[1][1])anti=false;
   if(degree<=1)l++;
   else starBalance=signs.some(e=>e[1])&&signs.some(e=>!e[1]);
   n++;
   for(const [j] of edges)visit(j,v);
  }
  visit(start,parent);
  let u=universal[n];
  if(n>=3){
   if(l===2)u=n+Number(anti&&[3,5,7].includes(n));
   else{
    u=Math.min(u,Math.ceil(1.5*(n+l)-2),4*n-2*l-4);
    if(l===3&&n>=5)u=Math.min(u,n+1);
    if(l>=n-2)u=Math.min(u,2*n-2);
    if(l===n-1&&starBalance)u=Math.min(u,2*n-3);
   }
  }
  return [n,u-n];
 }
 const parts=adj.map((edges,v)=>edges.map(([j])=>component(j,v)));
 const path=[];
 function width(jobs){
  jobs.sort((a,b)=>b[1]-a[1]);
  let added=0,M=0;
  for(const [b,t] of jobs){added+=b;M=Math.max(M,2*added+t-1);}
  return M;
 }
 let best=node.size+original;
 function pathSearch(v){
  path.push(v);
  const L=[],R=[],h=path.length;
  for(let i=0;i<h;i++)for(const [k,[j,out]] of adj[path[i]].entries()){
   if(path.includes(j))continue;
   const [b,d]=parts[path[i]][k], offset=out?h-1-i:i;
   (out?R:L).push([b,2*d+offset]);
  }
  best=Math.min(best,h+width(L)+width(R));
  for(const [j,out] of adj[v])if(out)pathSearch(j);
  path.pop();
 }
 for(let i=0;i<adj.length;i++)pathSearch(i);
 const result=best-node.size;
 if(result<0)throw Error("Impossible recursive seat value");
 memo.set(node,result);
 return result;
}
function queue(jobs,order,refined=false){
 // Twenty-seven offset buckets are enough here: 2*delta-depth ranges from -12 to 22.
 const sums=new Int16Array(36);
 for(const j of jobs)sums[2*(refined?spineDelta(j.node):mode17?j.node.d17:j.node.delta)-j.depth+13]+=j.node.size;
 let prefix=0;
 for(let h=sums.length-1;h>=0;h--)if(sums[h]){
  prefix+=sums[h];
  if(2*prefix+h-13>2*order)return false;
 }
 return true;
}
function directedArm(node,depth,order,jobs,refined=false){
 const before=jobs.length;
 for(const edge of node.children)if(edge.out)jobs.push({node:edge.node,depth});
 const total=jobs.reduce((v,j)=>v+j.node.size,0);
 if(queue(jobs,total,refined)){jobs.length=before;return true;}
 for(let i=before;i<jobs.length;i++){
  const chosen=jobs[i],last=jobs.pop();
  if(i<jobs.length)jobs[i]=last;
  const good=directedArm(chosen.node,depth+1,order,jobs,refined);
  if(i<jobs.length){jobs[i]=chosen;jobs.push(last);}
  else jobs.push(chosen);
  if(good){jobs.length=before;return true;}
 }
 jobs.length=before;
 return false;
}
const refinedCenter=[...residual],refinedArm=[...residual];
function classify(e,branches){
 mode17=(e===13);
 count[e]++;
 const jobs=[{node:single,depth:0},...branches.map(node=>({node,depth:0}))];
 if(queue(jobs,e+1)){center[e]++;return;}
 for(let i=1;i<jobs.length;i++){
  if(directedArm(jobs[i].node,1,e+1,jobs.filter((_,j)=>j!==i))){arm[e]++;return;}
 }
 if(e===13){
  residual[e]++;
  if(typeof receiver!=="undefined")receiver({t:e,s:branches.map(code).sort()});else process.stdout.write(JSON.stringify({t:e,s:branches.map(code).sort()})+'\n');
  emitted[e]++;
  return;
 }
 if(e===12)baseMiss[e]++;
 if(queue(jobs,e+1,true)){refinedCenter[e]++;return;}
 for(let i=1;i<jobs.length;i++){
  if(directedArm(jobs[i].node,1,e+1,jobs.filter((_,j)=>j!==i),true)){refinedArm[e]++;return;}
 }
 residual[e]++;
 if(e>=8){
  if(typeof receiver!=="undefined")receiver({t:e,s:branches.map(code).sort()});else process.stdout.write(JSON.stringify({t:e,s:branches.map(code).sort()})+'\n');
  emitted[e]++;
 }

}
for(let e=0;e<=max;e++)forests(e,false,B=>classify(e,B));
// Every order-12 type streamed, never retained in a catalogue.
// It contributes to t=12 as a sole branch, and to t=13 together
// with a singleton or joined by either signed edge to a new root.
let tally12=0,tally13=0;
forests(11,true,children=>{
 const node=create(children.slice());
 tally12++; classify(12,[node]);
 classify(13,[single,node]);
 classify(13,[create([{node,out:true}])]);
 classify(13,[create([{node,out:false}])]);
 tally13+=2;
});
// Remaining order-13 types have all child orders at most eleven.
forests(12,true,children=>{classify(13,[create(children)]);tally13++;});
if(tally12!==totalRooted[12]||tally13!==totalRooted[13])throw Error("Streamed root counts");
for(let e=0;e<=max;e++)if(count[e]!==totalOut[e])throw Error("Outward inventory mismatch "+e+" reported "+count[e]);
if(JSON.stringify(emitted.slice(8))!==JSON.stringify([3,15,143,1435,14455,283664]))throw Error("Expected residual ledger: "+emitted);
console.error(JSON.stringify({count,center,arm,refinedCenter,refinedArm,residual,baseMiss,emitted}));
