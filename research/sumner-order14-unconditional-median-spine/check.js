
"use strict";
const sizes=[[],[{children:[],size:1}]];
function forests(pool,n,k){
 const out=[],path=[];
 function rec(i,rem,parts){
  if(!rem){if(!parts)out.push(path.slice());return;}
  if(!parts)return;
  for(let j=i;j<pool.length;j++){
   const t=pool[j];if(t.size*parts>rem)break;
   path.push(t);rec(j,rem-t.size,parts-1);path.pop();
  }
 }
 rec(0,n,k);return out;
}
for(let n=2;n<=7;n++){
 const pool=sizes.flatMap(A=>A.flatMap(t=>[-1,1].map(dir=>({...t,dir}))));
 sizes[n]=Array.from({length:n-1},(_,i)=>forests(pool,n-1,i+1)).flat().map(children=>({children,size:n}));
}
const pool=sizes.flat(), singleton=pool[0];
function flatten(children){
 const A=[];
 function visit(x){
  const j=A.length;A.push([]);
  for(const t of x.children){
   const w=visit(t);
   A[j].push([w,t.dir]);A[w].push([j,-t.dir]);
  }
  return j;
 }
 visit({children});return A;
}
function key(A){
 function encode(v,p,s){
  return "("+A[v].filter(([w])=>w!==p).map(([w,e])=>(s*e===1?"+":"-")+encode(w,v,s)).sort().join("")+")";
 }
 return A.flatMap((_,v)=>[encode(v,-1,1),encode(v,-1,-1)]).sort()[0];
}
function branch(A,start,parent){
 const ids=[];
 function visit(v,p){
  ids.push(v);
  for(const [w] of A[v])if(w!==p)visit(w,v);
 }
 visit(start,parent);
 const index=new Map(ids.map((v,i)=>[v,i]));
 return ids.map(v=>A[v].filter(([w])=>index.has(w)).map(([w,d])=>[index.get(w),d]));
}
function biArbo(A){
 const n=A.length;
 if(n===1)return 1;
 let best=Infinity;
 for(let r=0;r<n;r++){
  let good=true,leaf=0,both=false;
  const count=(v,p,d)=>{
   if(A[v].length===1)leaf++;
   for(const [w,dir] of A[v])if(w!==p){
    if(dir!==d){good=false;continue;}
    count(w,v,d);
   }
  };
  for(const [w,d] of A[r])count(w,r,d);
  both=A[r].some(e=>e[1]===1)&&A[r].some(e=>e[1]===-1);
  if(good)best=Math.min(best,n+leaf-(both?2:1));
 }
 return best;
}
function seats(A){
 const n=A.length;
 if(n===1)return 1;
 let best=Math.ceil((18*n-23)/7),leaf=A.filter(e=>e.length===1).length;
 if(A.every(e=>e.length<=2)){
  const anti=A.every(e=>e.length!==2||e[0][1]===e[1][1]);
  return n+Number(anti&&[3,5,7].includes(n));
 }
 if(n>=5&&leaf===3)best=Math.min(best,n+1);
 if(leaf===4||n-leaf===2||n-leaf===1)best=Math.min(best,2*n-2);
 if(n===4&&A.some(e=>e.length===3&&Math.abs(e.reduce((s,[,d])=>s+d,0))===1))best=Math.min(best,5);
 return Math.min(best,biArbo(A));
}
function branchJobs(A,path,side,need){
 const all=[];
 for(const [i,v] of path.entries())for(const [w,dir] of A[v]){
  if(dir!==side||path.includes(w))continue;
  const d=need[v][w], n=d.n;
  const distance=side===-1?i:path.length-1-i;
  all.push({v,w,n,u:d.u,tail:2*(d.u-n)+distance});
 }
 return all.sort((a,b)=>b.tail-a.tail);
}
function width(jobs){
 let done=0,L=0;
 for(const job of jobs){
  done+=job.n;L=Math.max(L,2*done+job.tail-1);
 }
 return L;
}
function minimumSpine(A,need){
 let best=Infinity, pathBest=null,lr=null;
 function visit(path,v){
  path.push(v);
  const L=width(branchJobs(A,path,-1,need)),R=width(branchJobs(A,path,1,need));
  const bound=path.length+L+R;
  if(bound<best){best=bound;pathBest=path.slice();lr=[L,R];}
  for(const [w,dir] of A[v])if(dir===1)visit(path,w);
  path.pop();
 }
 for(let v=0;v<A.length;v++)visit([],v);
 return {best,path:pathBest,LR:lr};
}
function allNeeds(A){
 return A.map((e,v)=>Object.fromEntries(e.map(([w])=>{
  const B=branch(A,w,v);
  return [w,{n:B.length,u:seats(B)}];
 })));
}
function degreeSevenGate(A){
 return A.some(E=>[-1,1].some(d=>E.filter(([,t])=>t===-d).length>=7&&E.some(([v,t])=>t===d&&A[v].length===1)));
}
function coreSlackGate(A){
 function remove(x){
  const rest=A.map((_,i)=>i).filter(i=>i!==x), index=new Map(rest.map((v,i)=>[v,i]));
  return rest.map(v=>A[v].filter(([w])=>w!==x).map(([w,d])=>[index.get(w),d]));
 }
 return A.some(E=>[-1,1].some(d=>E.filter(([,t])=>t===-d).length>=6&&E.some(([v,t])=>t===d&&A[v].length===1&&biArbo(remove(v))<=23)));
}


function extendedPopulation(){
 const seen=new Map(), degrees=[], allHistogram={}, oldConditionalGate=0;
 let selected=0,nonBi=0,nExisting=0;
 for(let d=6;d<=12;d++){
  const local=new Set();let raw=0,atMost=0,max=0;
  for(let s=1;s<=13-d;s++){
   const L=forests(pool,13-s,d),R=[];
   for(let k=0;k<=s-1;k++)R.push(...forests(pool,s-1,k));
   for(const v of L)for(const w of R){
    const T=flatten([...v.map(x=>({...x,dir:-1})),...[singleton,...w].map(x=>({...x,dir:1}))]);
    raw++;
    const token=key(T);
    if(local.has(token))continue;
    local.add(token);
    let profile=seen.get(token);
    if(!profile){
     const needs=allNeeds(T), result=minimumSpine(T,needs);
     verifyCertificate(T,result,needs);
     profile={bound:result.best,bi:biArbo(T)<Infinity,old:degreeSevenGate(T),slack:coreSlackGate(T)};
     seen.set(token,profile);
    }
    if(profile.bound<=25)atMost++;
    max=Math.max(max,profile.bound);
   }
  }
  degrees.push({d,raw,classes:local.size,atMost,max});
 }
 let highOverlap=0;
 for(const x of seen.values()){
  allHistogram[x.bound]=(allHistogram[x.bound]||0)+1;
  if(x.bound<=25){selected++;if(!x.bi)nonBi++;}
  if(x.old)highOverlap++;
  if(x.slack)nExisting++;
 }
 return {degrees,union:seen.size,selected,nonBi,highOverlap,nExisting,allHistogram};
}


function verifyCertificate(A,cert,need){
 const M=new Set(cert.path), edges=A.flatMap((E,v)=>E.filter(([w,d])=>d===1).map(([w])=>[v,w]));
 if(M.size!==cert.path.length||cert.path.slice(1).some((w,i)=>!edges.some(([a,b])=>a===cert.path[i]&&b===w)))throw Error('invalid path');
 const sp=cert.path.length;
 if(cert.best!==sp+cert.LR[0]+cert.LR[1])throw Error('invalid interval total');
 let work=0;
 for(let lane=0;lane<2;lane++){
  const queue=branchJobs(A,cert.path,lane===0?-1:1,need), interval=cert.LR[lane];
  let consumed=0;
  for(const {v,u,n} of queue){
   const i=cert.path.indexOf(v), distance=lane===0?i:sp-1-i;
   const safe=Math.ceil((interval+distance)/2)-distance-consumed;
   if(safe<u)throw Error('explicit neighbor inequality failed');
   consumed+=n;
  }
  work+=consumed;
 }
 if(work+sp!==A.length)throw Error('unaccounted branch');
}
function graftCheck(){
 function rooted(A){
  function visit(v,p){return "("+A[v].filter(([u])=>u!==p).map(([u,d])=>(d===1?"+":"-")+visit(u,v)).sort().join("")+")";}
  return visit(0,-1);
 }
 let cur=new Map([["()",[[]]]]);
 const checked=[1];
 for(let t=2;t<=7;t++){
  const next=new Map();
  for(const A of cur.values())for(let v=0;v<t-1;v++)for(const sign of [-1,1]){
   const B=A.map(E=>E.slice());B.push([[v,-sign]]);B[v].push([t-1,sign]);
   next.set(rooted(B),B);
  }
  const direct=new Set(sizes[t].map(x=>rooted(flatten(x.children))));
  if(next.size!==direct.size||[...next.keys()].some(k=>!direct.has(k)))throw Error('rooted generators disagree');
  checked.push(next.size);cur=next;
 }
 return checked;
}


function controls(){
 let seed=0x3b4e4a17;
 const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 function tournament(n){
  const G=Array.from({length:n},()=>new Uint8Array(n));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
   const d=(rand()>>>16)&1;G[a][b]=d;G[b][a]=1-d;
  }
  return G;
 }
 function localMedian(G){
  const order=G.map((_,i)=>i);
  function improve(){
   for(let a=0;a<order.length;a++){
    let count=0;
    for(let b=a+1;b<order.length;b++){
     count+=G[order[a]][order[b]];
     if(2*count<b-a){
      order.splice(b,0,order.splice(a,1)[0]);return true;
     }
    }
   }
   for(let b=order.length-1;b>=0;b--){
    let count=0;
    for(let a=b-1;a>=0;a--){
     count+=G[order[a]][order[b]];
     if(2*count<b-a){
      order.splice(a,0,order.splice(b,1)[0]);return true;
     }
    }
   }
   return false;
  }
  let moves=0;
  while(improve())if(++moves>=G.length**2)throw Error('nonprogressing local median');
  return order;
 }
 function embed(A,cert,G){
  const order=localMedian(G),{path,LR:[left,right]}=cert;
  const pool=[order.slice(0,left),order.slice(left+path.length)];
  if(pool[1].length!==right)throw Error('seat calculation');
  const map=new Int16Array(A.length).fill(-1);
  path.forEach((v,i)=>{map[v]=order[left+i];});
  function collect(v,p){
   return [v,...A[v].flatMap(([w])=>w===p?[]:collect(w,v))];
  }
  function useVertices(ids,candidates){
   const U=new Set();
   function search(i){
    if(i===ids.length)return true;
    const v=ids[i];
    for(const w of candidates){
     if(U.has(w))continue;
     if(A[v].some(([j,d])=>map[j]>=0&&!((d===1)?G[w][map[j]]:G[map[j]][w])))continue;
     map[v]=w;U.add(w);
     if(search(i+1))return true;
     map[v]=-1;U.delete(w);
    }
    return false;
   }
   if(!search(0))throw Error('could not embed branch within reserved vertices');
  }

  const need=allNeeds(A);
  for(const [side,dir] of [[0,-1],[1,1]]){
   const jobs=branchJobs(A,path,dir,need);
   for(const {v,w,u} of jobs){
    const chosen=[];
    for(const x of pool[side]){
     if(dir===1?G[map[v]][x]:G[x][map[v]])chosen.push(x);
     if(chosen.length===u)break;
    }
    if(chosen.length!==u)throw Error('bad seat guarantee');
    const vertices=collect(w,v);
    useVertices(vertices,chosen);
    const embedded=new Set(vertices.map(x=>map[x]));
    pool[side]=pool[side].filter(x=>!embedded.has(x));
   }
  }
  if(map.some(x=>x<0)||new Set(map).size!==A.length)throw Error('noninjective embedding');
  for(const [u,arcs] of A.entries())for(const [v,d] of arcs)
   if(d===1&&!G[map[u]][map[v]])throw Error('arc not respected');
 }
 const report=[];
 for(let i=0;i<25;i++){
  const k=2+rand()%6, n=8+(rand()>>>16)%7;
  const A=Array.from({length:n},()=>[]);
  const arc=(u,v,d)=>{A[u].push([v,d]);A[v].push([u,-d]);};
  for(let u=1;u<k;u++)arc(u-1,u,1);
  for(let u=k;u<n;){
   const r=(rand()>>>16)%k, branchOrder=Math.min(1+(rand()>>>16)%3,n-u);
   arc(r,u,(rand()>>>16)&1?1:-1);
   for(let j=1;j<branchOrder;j++)arc(u+j-1,u+j,(rand()>>>16)&1?1:-1);
   u+=branchOrder;
  }
  const C=minimumSpine(A,allNeeds(A));report.push(C.best);
  for(let j=0;j<4;j++)embed(A,C,tournament(C.best));
 }
 return {hosts:100,min:Math.min(...report),max:Math.max(...report)};
}

console.log(JSON.stringify({population:extendedPopulation(),rootedGeneration:graftCheck(),controls:controls()},null,2));
