// Outward-only arm replay. Argument controls maximum outward excess (default eleven).
const max=11;
const universal=[0,1,2,4,6,8,10,15,18,20,21,22,23,24];
if(!Number.isInteger(max)||max<1||max>12)throw Error("Choose outward excess between 1 and 12");
const catalogue=Array.from({length:max},()=>[]);
const count=new Array(max+1).fill(0),center=[...count],arm=[...count],residual=[...count];
const totalRooted=[0,1,2,7,26,107,458,2058,9498,44947,216598,1059952,5251806];
const totalOut=[1,1,3,10,39,160,702,3177,14830,70678,342860,1686486,8393681];

function create(children){
 let size=1,attachedLeaves=0;
 for(const edge of children){size+=edge.node.size;attachedLeaves+=edge.node.attachedLeaves;}
 attachedLeaves||=1;
 const leaves=attachedLeaves+Number(children.length===1);
 let bound=universal[size];
 if(size>=3){
  if(leaves===2)bound=size+Number([3,5,7].includes(size)); // Conservative for these three whole path orders.
  else{
   bound=Math.min(bound,Math.ceil(1.5*(size+leaves)-2),4*size-2*leaves-4);
   if(leaves===3&&size>=5)bound=Math.min(bound,size+1);
   if(leaves>=size-2)bound=Math.min(bound,2*size-2);
  }
 }
 return {size,attachedLeaves,delta:bound-size,children};
}
const single=create([]);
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
for(let b=1;b<max;b++){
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

function code(A,r,parent,flip){
 return "("+A[r].filter(e=>e[0]!==parent).map(([to,sign])=>(sign===flip?"+":"-")+code(A,to,r,flip)).sort().join("")+")";
}
function unrooted(node){
 const A=[];
 function grow(N){
  const v=A.length;A.push([]);
  for(const {node,out} of N.children){const w=grow(node);A[v].push([w,out]);A[w].push([v,!out]);}
  return v;
 }
 grow(node);
 const degree=A.map(x=>x.length),leaves=degree.flatMap((x,i)=>x<=1?[i]:[]);
 let count=A.length,first=0,last=leaves.length;
 while(count>2){
  count-=last-first;
  for(let k=first;k<last;k++)for(const [w] of A[leaves[k]])if(--degree[w]===1)leaves.push(w);
  first=last;last=leaves.length;
 }
 return leaves.slice(first,last).flatMap(r=>[code(A,r,-1,true),code(A,r,-1,false)]).sort()[0];
}
const out=[];
for(const b of [8,9,10]){
 const known=new Map();
 const surplus=[9,10,10][b-8];
 const failed=[];
 for(const node of catalogue[b]){
  if(node.delta<=surplus)continue;
  const key=unrooted(node);
  let d=known.get(key);
  if(d===undefined){
   d=spineDelta(node);known.set(key,d);
   if(d>surplus)failed.push(key);
  }
 }
 out.push({b,surplus,unrootedLarge:known.size,failures:failed.length,failed});
}
console.log(JSON.stringify(out));
