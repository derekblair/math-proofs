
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
for(let n=2;n<=9;n++){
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
const memo=new Map();
function seatsRaw(A){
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
 const bi=biArbo(A);
 if(!Number.isFinite(bi))best=Math.min(best,4*n-2*leaf-4);
 return Math.min(best,bi,Math.ceil(1.5*(n+leaf)-2));
}
function seats(A){
 const raw=seatsRaw(A);
 if(A.length<4||A.length>9||raw===A.length)return raw;
 const k=key(A);if(memo.has(k))return memo.get(k);
 const z=Math.min(raw,minimumSpine(A,allNeeds(A)).best);
 memo.set(k,z);return z;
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
 const examples=new Map(), residual=[], overlapHist={}, strictHist={}, sHist={}, seen=new Map(), degrees=[], allHistogram={}, oldConditionalGate=0;
 let selected=0,nonBi=0,nExisting=0;
 for(let d=4;d<=4;d++){
  const local=new Set();let raw=0,atMost=0,max=0,hist={};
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
     const high=T.some(E=>[-1,1].some(d=>E.filter(([,t])=>t===-d).length>=5&&E.some(([v,t])=>t===d&&T[v].length===1)));
     const needs=allNeeds(T), result=minimumSpine(T,needs); (high?overlapHist:strictHist)[result.best]=((high?overlapHist:strictHist)[result.best]??0)+1; if(!high){const p=sHist[s]??(sHist[s]={});p[result.best]=(p[result.best]??0)+1;}
     verifyCertificate(T,result,needs);if(!high&&result.best>25)residual.push({A:T,C:result,needs});
     if(![-1,1].some(sign=>T.some(E=>E.filter(([,t])=>t===-sign).length===d&&E.some(([v,t])=>t===sign&&T[v].length===1))))throw Error('shape not eligible');
     const ek=d+':'+result.best; let ss=examples.get(ek); if(!ss){ss=[];examples.set(ek,ss);}if(ss.length<3)ss.push({A:T,C:result});
     profile={bound:result.best,bi:biArbo(T)<Infinity,old:degreeSevenGate(T),slack:false};
     seen.set(token,profile);
    }
    if(profile.bound<=25)atMost++;
    max=Math.max(max,profile.bound);hist[profile.bound]=(hist[profile.bound]??0)+1;
   }
  }
  degrees.push({d,raw,classes:local.size,atMost,max,hist});
 }
 let highOverlap=0;
 for(const x of seen.values()){
  allHistogram[x.bound]=(allHistogram[x.bound]||0)+1;
  if(x.bound<=25){selected++;if(!x.bi)nonBi++;}
  if(x.old)highOverlap++;
  if(x.slack)nExisting++;
 }
 return {residual,degrees,overlapHist,strictHist,sHist,union:seen.size,selected,nonBi,highOverlap,nExisting,allHistogram};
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
 for(let t=2;t<=9;t++){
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


function literalAudit(samples){
 let checked=0,moves=0,greedyJobs=0,arcs=0;
 let seed=0x9a361cd1;
 function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
 function host(n,mode){
  const edge=(i,j)=>{const a=i%7,b=j%7,d=(b-a+7)%7;
   if(mode===0)return true;
   if(mode===1)return [1,2,4].includes(d)||a===b;
   if(mode===2)return 2*(j-i)<=n;
   if(mode===3)return (i<n/2&&j>=n/2)||((i+j)%3===0);
   return (rng()&1)===1;};
  const G=Array.from({length:n},()=>new Uint8Array(n));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){G[i][j]=+edge(i,j);G[j][i]=1-G[i][j];}
  return G;
 }
 function findOrder(G){
  let order=G.map((_,i)=>i).reverse(),n=G.length;
  for(;;){
   let gain=0,candidate=null;
   // Adjacent transposition is the length-two case. These are both
   // one-endpoint rotations of every contiguous interval.
   for(let l=0;l<n;l++)for(let r=l+1;r<n;r++){
    let a=0,b=0;
    for(let i=l+1;i<=r;i++)a+=G[order[i]][order[l]]-G[order[l]][order[i]];
    for(let i=l;i<r;i++)b+=G[order[r]][order[i]]-G[order[i]][order[r]];
    if(a>gain){gain=a;candidate=[l,r];}if(b>gain){gain=b;candidate=[r,l];}
   }
   if(!candidate)break;
   let [u,v]=candidate;order.splice(v,0,order.splice(u,1)[0]);moves++;
  }
  for(let l=0;l<n;l++)for(let r=l+1;r<n;r++){
   let a=0,b=0;for(let i=l+1;i<=r;i++)a+=G[order[l]][order[i]];
   for(let i=l;i<r;i++)b+=G[order[i]][order[r]];
   if(a*2<r-l||b*2<r-l)throw Error('literal endpoint feedback audit');
  }return order;
 }
 function embed(A,C,G){
  const perm=findOrder(G), adj=Array.from({length:A.length},()=>[]);
  for(let v=0;v<A.length;v++)for(const [w,e] of A[v])if(e===1)adj[v].push(w);
  const [L,R]=C.LR,P=C.path,seen=new Set(P),im=new Array(A.length).fill(-1),taken=new Set();
  P.forEach((v,i)=>{im[v]=perm[L+i];taken.add(im[v]);});
  for(const side of [-1,1]){
   const jobs=[];
   P.forEach((v,i)=>{for(const [w,e] of A[v])if(e===side&&!seen.has(w)){
    const nodes=[w], have=new Set([v,w]);
    for(let j=0;j<nodes.length;j++)for(const [u] of A[nodes[j]])if(!have.has(u)){have.add(u);nodes.push(u);}
    const B=nodes.map(u=>A[u].filter(([q])=>q!==v).map(([q,e])=>[nodes.indexOf(q),e]));
    const need=seats(B),d=side===-1?i:P.length-1-i;
    jobs.push({nodes,v,need,t:2*(need-nodes.length)+d});
   }});
   jobs.sort((a,b)=>b.t-a.t);
   const block=side===-1?perm.slice(0,L):perm.slice(L+P.length,L+P.length+R);
   for(const {nodes,v,need} of jobs){
    const set=block.filter(w=>!taken.has(w)&&(side===-1?G[w][im[v]]:G[im[v]][w])).slice(0,need);
    if(set.length!==need)throw Error('physical candidate count');
    function rec(i){
     if(i===nodes.length)return true;
     const x=nodes[i];
     for(const w of set){
      if(taken.has(w)||A[x].some(([y,e])=>im[y]>=0&&!(e===1?G[w][im[y]]:G[im[y]][w])))continue;
      im[x]=w;taken.add(w);
      if(rec(i+1))return true;
      im[x]=-1;taken.delete(w);
     }
     return false;
    }
    if(!rec(0))throw Error('independent physical branch placement');
    greedyJobs++;
   }
  }
  if(im.includes(-1)||new Set(im).size!==A.length)throw Error('not injective');
  adj.forEach((o,v)=>o.forEach(w=>{if(!G[im[v]][im[w]])throw Error("literal arc");arcs++;}));checked++;
 }
 for(const {A,C} of samples)for(let k=0;k<5;k++)embed(A,C,host(C.best,k));
 return {templates:samples.length,hosts:checked,moves,jobs:greedyJobs,verifiedArcs:arcs};
}


function models(h,global){
 const pairs=[],N=Array.from({length:h},()=>new Uint8Array(h));
 for(let i=0;i<h;i++)for(let j=i+1;j<h;j++){if(j===i+1)N[i][j]=1;else pairs.push([i,j]);}
 const A=[], F=new Uint8Array(1<<h);
 for(let bits=0;bits<(1<<pairs.length);bits++){
  for(const [k,[i,j]] of pairs.entries()){N[i][j]=bits>>k&1;N[j][i]=1-N[i][j];}
  let okay=true;
  for(let i=0;i<h&&okay;i++)for(let j=i+1;j<h&&okay;j++){
   let a=0,b=0;for(let k=i+1;k<=j;k++)a+=N[i][k];for(let k=i;k<j;k++)b+=N[k][j];
   if(2*a<j-i||2*b<j-i)okay=false;
  }
  if(!okay)continue;
  if(global){
   let score=0;for(let i=0;i<h;i++)for(let j=i+1;j<h;j++)score+=N[i][j];
   for(let S=1;S<1<<h;S++){
    let best=0;for(let v=0;v<h;v++)if(S>>v&1){
     const T=S^(1<<v);let pts=0;for(let u=0;u<h;u++)if(T>>u&1)pts+=N[u][v];
     best=Math.max(best,F[T]+pts);
    }F[S]=best;
   }
   if(F.at(-1)!==score)continue;
  }
  A.push(N.map(x=>[...x]));
 }
 const masks=Array.from({length:h},()=>Array(h).fill(0n));
 for(const [k,a] of A.entries())for(let i=0;i<h;i++)for(let j=0;j<h;j++)if(a[i][j])masks[i][j]|=1n<<BigInt(k);
 return {h,masks,A,full:(1n<<BigInt(A.length))-1n};
}
function cores(A,k){
 const seen=new Set();let cur=A.map((_,i)=>1<<i);
 for(let t=1;t<k;t++){
  const nxt=new Set();
  for(const M of cur)for(let i=0;i<A.length;i++)if(M>>i&1)for(const [j] of A[i])if(!(M>>j&1))nxt.add(M|(1<<j));
  cur=[...nxt];
 }
 return cur;
}
function testCore(T,mask,model,target){
 const {A,needs}=T,{h,masks,full}=model;
 const vs=A.flatMap((_,v)=>mask>>v&1?[v]:[]);
 const edges=[],jobs=[[],[]];
 vs.forEach((v,i)=>{for(const [w,e] of A[v]){
  if(mask>>w&1){if(e===1)edges.push([i,vs.indexOf(w)]);}
  else{const {n,u}=needs[v][w];jobs[e===-1?0:1].push({i,n,base:2*(u-n)});}
 }});
 function ww(J,side,pp){
  let z=0,run=0;const vals=J.map(({i,n,base})=>[base+(side===0?pp[i]:h-1-pp[i]),n]);
  vals.sort((a,b)=>b[0]-a[0]);for(const [t,n] of vals){run+=n;z=Math.max(z,2*run+t-1);}return z;
 }
 const zero=jobs.map(side=>{let run=0,z=0;for(const j of side.slice().sort((a,b)=>b.base-a.base)){run+=j.n;z=Math.max(z,2*run+j.base-1);}return z;});
 if(zero[0]+zero[1]+h>target)return null;
 const image=[],cov=Array(target-h+1).fill(0n),free=new Set();
 const bySite=jobs.map((side)=>vs.map((_,i)=>side.filter(j=>j.i===i).sort((a,b)=>b.base-a.base)));
 function origin(J){let run=0,w=0;for(const j of J){run+=j.n;w=Math.max(w,2*run+j.base-1);}return w;}
 const siteW=bySite.map(side=>side.map(origin));
 function boundSplit(L){
  const R=target-h-L;
  const intervals=vs.map((_,i)=>[
   bySite[1][i].length?Math.max(0,h-1+siteW[1][i]-R):0,
   bySite[0][i].length?Math.min(h-1,L-siteW[0][i]):h-1
  ]).sort((a,b)=>a[1]-b[1]);
  let used=0;
  for(const [lo,hi] of intervals){
   let p=lo;while(p<=hi&&(used>>p&1))p++;
   if(p>hi)return false;
   used|=1<<p;
  }return true;
 }
 for(let l=zero[0];l<=target-h-zero[1];l++)if(boundSplit(l))free.add(l);
 if(!free.size)return null;
 function search(i,used,M){
  if(i===vs.length){
   const l=ww(jobs[0],0,image),r=ww(jobs[1],1,image);
   for(let x=l;x<=target-h-r;x++)if(free.has(x)){cov[x]|=M;if(cov[x]===full)return x;}
   return null;
  }
  for(let q=0;q<h;q++)if(!(used>>q&1)){
   image[i]=q;let N=M;
   for(const [a,b] of edges)if(Math.max(a,b)===i){N&=masks[image[a]][image[b]];if(N===0n)break;}
   if(N!==0n){const r=search(i+1,used|(1<<q),N);if(r!==null)return r;}
  }
  return null;
 }
 const l=search(0,0,full);
 return l===null?null:{core:vs,h,L:l,R:target-h-l};
}

function factorialModels(h){
 const ids=[...Array(h).keys()], all=[],pairs=[],perms=[];
 function permutation(remaining,start,out){
  if(!remaining.length){out.push(start);return;}
  for(const x of remaining)permutation(remaining.filter(y=>x!==y),[...start,x],out);
 }
 permutation(ids,[],perms);
 for(const x of ids)for(const y of ids)if(x<y)pairs.push([x,y]);
 for(let bits=0;bits<2**pairs.length;bits++){
  const D=ids.map(()=>ids.map(()=>0));
  pairs.forEach(([x,y],i)=>{D[x][y]=bits>>i&1;D[y][x]=1-D[x][y];});
  // A descending adjacent edge is improved by swapping only those endpoints.
  if(ids.slice(1).some(i=>!D[i-1][i]))continue;
  const F=perm=>pairs.filter(([i,j])=>D[perm[i]][perm[j]]).length, base=F(ids);
  if(!perms.some(p=>F(p)>base))all.push(D);
 }
 return {perms,all};
}
function independentVerify(T,C,W,target){
 const {A}=T,{core,h,L,R}=C;
 if(L<0||R<0||h+L+R!==target||new Set(core).size!==core.length)throw Error('literal core receipt size');
 const taken=new Set(core), copied=[];
 function component(v){
  const xs=[v],seen=new Set([v]);
  for(let i=0;i<xs.length;i++)for(const [w] of A[xs[i]])if(!taken.has(w)&&!seen.has(w)){xs.push(w);seen.add(w);}
  return xs;
 }
 const outside=new Set(A.map((_,v)=>v).filter(v=>!taken.has(v)));let represented=core.length;
 while(outside.size){
  const comp=component(outside.values().next().value);
  comp.forEach(v=>outside.delete(v));represented+=comp.length;
  const incoming=comp.flatMap(v=>A[v].filter(([u])=>taken.has(u)));
  if(incoming.length!==1)throw Error('unique component attachment');
  const [p,dir]=incoming[0], d=comp.map(v=>A[v].flatMap(([w,e])=>comp.includes(w)?[[comp.indexOf(w),e]]:[]));
  copied.push({p,left:dir===1,n:comp.length,u:seats(d)});
 }
 if(represented!==A.length)throw Error('comp partition');
 const pos=Object.fromEntries(core.map((v,i)=>[v,i]));
 const admissible=[];
 for(const p of W.perms){
  const f=v=>p[pos[v]];
  let good=true;
  for(const left of [true,false]){
   const width=left?L:R;
   const work=copied.filter(j=>j.left===left).map(j=>{
    const d=left?f(j.p):h-1-f(j.p);
    return {...j,deadline:Math.floor((width-d+1)/2)-j.u+j.n};
   }).sort((a,b)=>a.deadline-b.deadline);
   let done=0;
   for(const j of work){done+=j.n;if(done>j.deadline){good=false;break;}}
  }
  if(good)admissible.push(p.slice(0,core.length));
 }
 for(const D of W.all)if(!admissible.some(emb=>core.every(v=>A[v].every(([w,e])=>
  e!==1||!taken.has(w)||D[emb[pos[v]]][emb[pos[w]]]))))throw Error('literal global-model replay cannot embed');
 return W.all.length;
}


const {createHash}=require('node:crypto');
const P=extendedPopulation();
function sig(A){return A.map(row=>row.join('')).join('');}
if(P.union!==216807||Object.values(P.strictHist).join()!=="39,606,5129,19716,59344,71827,52232,4092,1364,775,156,69"||P.residual.length!==6456)throw Error('wrong degree-four census');
const F=[3,4,5,6].map(h=>models(h,true)), W=[3,4,5,6].map(factorialModels);
for(let i=0;i<F.length;i++)if(F[i].A.map(sig).sort().join()!==W[i].all.map(sig).sort().join())throw Error('model mismatch');
const result={25:{},26:{},unsettled:{},checked:0};let i=0;
const solved=[],unsolved=[],at25miss=[];
for(const T of P.residual){
 let C=null,target=25;
 function fit(q){
  for(const k of [3,4,5,6])for(const f of F)if(k<=f.h)
   for(const K of cores(T.A,k)){
    const d=testCore(T,K,f,q); if(d)return d;
   }
  return null;
 }
 C=fit(25);
 if(!C)at25miss.push(key(T.A));
 if(!C&&T.C.best>26){target=26;C=fit(26);}
 if(C){
  const c=C.core.length+':'+C.h;
  result[target][c]=(result[target][c]??0)+1;result.checked+=independentVerify(T,C,W[C.h-3],target);
  solved.push([key(T.A),T.C.best,target,C]);
 }else{
  result.unsettled[T.C.best]=(result.unsettled[T.C.best]??0)+1;
  unsolved.push([key(T.A),T.C.best]);
 }
 i++;
}
const compare=(a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0;
solved.sort(compare);unsolved.sort(compare);
const hash=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
const roots=graftCheck();
if(roots.join()!=="1,2,7,26,107,458,2058,9498,44947")throw Error('graft size');
if(JSON.stringify(at25miss.sort())!=="[\"(+()+()+()+()+()+()+(+(+(+()-()-()-()))))\",\"(+()+()+()+()+(+()-()-()-(+()+()+()+())))\",\"(+()+()+()+(+(+(-(+(-(+()+()+()-())))))))\",\"(+()+()+()+(-(+(-(+()+())-(+()+()))))-())\",\"(+()+()+(+()-(+()+())-(+()+())-(+()+())))\"]")throw Error('exact five-miss keys');
if(result.checked!==62207||solved.length!==6455||unsolved.length!==1||
   hash(solved)!=="1d6af5ecdb26fdac1db4667752d14695589e4b6592a590ef94073d6f249aeef9")
 throw Error("receipt mismatch");
console.log(JSON.stringify({strictHist:P.strictHist,overlapHist:P.overlapHist,population:P.union,fromCore:result,solved:solved.length,unsolved:unsolved.length,sha:hash(solved),at25miss,missSHA:hash(unsolved),roots},null,2));
