const census=(()=>{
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
function minimumSpine(A,need,center=null){
 let best=Infinity, pathBest=null,lr=null;
 function visit(path,v){
  path.push(v);
  if(center===null||path.includes(center)){
    const L=width(branchJobs(A,path,-1,need)),R=width(branchJobs(A,path,1,need));
    const bound=path.length+L+R;
    if(bound<best){best=bound;pathBest=path.slice();lr=[L,R];}
  }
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

function maxOpposite(A){
 return Math.max(0,...A.flatMap(E=>E.filter(([w])=>A[w].length===1).map(([,d])=>E.filter(([,e])=>e!==d).length)));
}

function rootKey(A){
 function encode(v,p){
  return "("+A[v].filter(([w])=>w!==p).map(([w,e])=>(e===1?"+":"-")+encode(w,v)).sort().join("")+")";
 }
 return encode(0,-1);
}
function needsAwayFromCenter(A){
 const need=A.map(()=>({}));
 function walk(v,p){
  for(const [w] of A[v])if(w!==p){
   const B=branch(A,w,v);need[v][w]={n:B.length,u:seats(B)};
   walk(w,v);
  }
 }
 walk(0,-1);return need;
}
return {flatten,rootKey,maxOpposite,needsAwayFromCenter,minimumSpine,verifyCertificate,seats};})();
const adaptive=(()=>{
"use strict";
function pop(n){n=n-((n>>>1)&0x55555555);n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function slots(h){
 const E=[];
 for(let j=2;j<h;j++)for(let i=0;i<j-1;i++)E.push([i,j]);
 return E;
}
function bitIndex(i,j){return (j-1)*(j-2)/2+i;}
function dropFirst(h,word){
 let result=0;
 for(const [i,j] of slots(h))if(i>0&&(word>>>bitIndex(i,j)&1))result|=1<<bitIndex(i-1,j-1);
 return result;
}
function inMasks(h,word,exclude=false){
 const X=new Uint16Array(h);
 for(let j=1;j<h;j++)for(let i=0;i<j;i++){
  if(exclude&&i===0&&j===h-1)continue;
  if(j-i>1&&(word>>>bitIndex(i,j)&1))X[i]|=1<<j;else X[j]|=1<<i;
 }
 return X;
}
function directDP(h,word){
 const incoming=inMasks(h,word), r=new Uint8Array(1<<h);
 for(let S=1;S<r.length;S++){
  let best=0;
  for(let ss=S;ss;ss&=ss-1){
   const low=ss&-ss,v=31-Math.clz32(low),rest=S^low;
   best=Math.max(best,r[rest]+pop(incoming[v]&rest));
  }
  r[S]=best;
 }
 return r;
}
function join(h,records,keepDP=true,verify="none"){
 const prefixMask=(1<<slots(h-2).length)-1;
 const bySuffix=new Map();
 for(const r of records){
  const k=dropFirst(h-1,r.word);
  if(!bySuffix.has(k))bySuffix.set(k,[]);
  bySuffix.get(k).push(r);
 }
 const head=1, tail=1<<(h-1), both=head|tail, E=1<<bitIndex(0,h-1);
 const A=new Uint8Array(1<<(h-2)), B=new Uint8Array(A.length);
 const result=[];
 let candidates=0, invalid=0, forwardOnly=0, bothValid=0, directChecked=0;
 const idTotal=h*(h-1)/2;
 for(const suffix of records){
  const k=suffix.word&prefixMask, prefixes=bySuffix.get(k);
  if(!prefixes)continue;
  const newEdges=suffix.word>>>slots(h-2).length<< (bitIndex(0,h-1)+1);
  for(const prefix of prefixes){
   candidates++;
   const word=prefix.word|newEdges, inbound=inMasks(h,word,true);
   for(let S=0;S<A.length;S++){
    const middle=S<<1, M=middle|both;
    let af=prefix.dp[middle|head]+pop(inbound[h-1]&middle);
    let ab=suffix.dp[(middle|tail)>>>1]+pop(inbound[0]&middle);
    for(let m=S;m;m&=m-1){
     const x=m&-m, v=32-Math.clz32(x);
     const g=pop(inbound[v]&(M^(x<<1)));
     af=Math.max(af,g+A[S^x]);
     ab=Math.max(ab,g+B[S^x]);
    }
    A[S]=af;B[S]=ab;
   }
   const id=idTotal-pop(word)-1;
   const admissible=[A.at(-1)<=id&&B.at(-1)<=id+1,A.at(-1)<=id&&B.at(-1)+1<=id];
   if(admissible[0]&&!admissible[1])forwardOnly++;
   else if(admissible[1])bothValid++;
   else invalid++;
   for(let backward=0;backward<2;backward++){
    const w=word|(backward?E:0);
    if(verify==="all"||(verify==="sample"&&(w%1021===0||w===0))){
     const direct=directDP(h,w);
     if((direct.at(-1)===idTotal-pop(w))!==admissible[backward])throw Error('literal verdict differs');
     if(admissible[backward]&&keepDP){
      for(const [S,val] of direct.entries()){
       const d=(S&both)===both?Math.max(A[S>>>1&(A.length-1)]+1-backward,B[S>>>1&(A.length-1)]+backward):(S&1)?prefix.dp[S]:suffix.dp[S>>>1];
       // For subsets lacking both endpoints, one of the two proper intervals contains the subset.
       if((S&both)===both&&d!==val)throw Error('cached two-boundary optimum differs');
      }
     }
     directChecked++;
    }
    if(!admissible[backward])continue;
    let dp=null;
    if(keepDP){
     dp=new Uint8Array(1<<h);
     for(let S=0;S<dp.length;S++){
      if((S&both)===both){
       const j=S>>>1&(A.length-1);
       dp[S]=Math.max(A[j]+1-backward,B[j]+backward);
      }else dp[S]=(S&tail)?suffix.dp[S>>>1]:prefix.dp[S];
     }
    }
    result.push({word:w,dp});
   }
  }
 }
 if(result.length!==forwardOnly+2*bothValid||new Set(result.map(x=>x.word)).size!==result.length)
  throw Error('join accounting or duplicate words');
 return {result,candidates,invalid,forwardOnly,bothValid,directChecked};
}


function checkIndependent(h,previous,actual,all=false){
 const previousWords=new Set(previous.map(x=>x.word)), passed=new Set(actual.map(x=>x.word));
 const width=slots(h-1).length, grow=h-2, overlap=slots(h-2).length;
 const poptab=Array.from({length:1<<h},(_,i)=>pop(i));
 const sizes=Array.from({length:1<<h},(_,i)=>poptab[i]),F=(1<<h)-1;
 const k=h>>1, limit=h-k, sub=[],first=[];
 for(let S=1;S<=F;S++){
  if(sizes[S]<=limit)sub.push(S);
  if(sizes[S]===k)first.push(S);
 }
 const dp=new Uint8Array(1<<h);
 function valid(w){
  const x=inMasks(h,w), deg=Array.from(x,y=>h-1-poptab[y]), identity=h*(h-1)/2-pop(w);
  for(const S of sub){
   let best=0;
   for(let X=S;X;X&=X-1){
    const bit=X&-X,v=31-Math.clz32(bit),R=S^bit;
    const m=dp[R]+poptab[x[v]&R];if(m>best)best=m;
   }
   dp[S]=best;
  }
  for(const S of first){
   let d=-k*(k-1)/2;
   for(let T=S;T;T&=T-1)d+=deg[31-Math.clz32(T&-T)];
   if(dp[S]+dp[F^S]+d>identity)return false;
  }
  return true;
 }
 let checked=0,yes=0,rejections=0,outerJoins=0;
 for(const {word} of previous){
  const edgePrefix=dropFirst(h-1,word);
  for(let newCol=0;newCol<1<<grow;newCol++){
   const suf=edgePrefix|((newCol>>>1)<<overlap);
   if(!previousWords.has(suf))continue;
   outerJoins++;
   const attempt=word|(newCol<<width);
   if(!all&&attempt%1013!==0&&attempt!==0)continue;
   const out=valid(attempt);
   if(out!==passed.has(attempt))throw Error('independent split-score disagreement');
   if(out)yes++;else rejections++;
   checked++;
  }
 }
 if(all&&yes!==actual.length)throw Error('independent count mismatch');
 return {checked,yes,rejections,outerJoins};
}
function fingerprint(A){
 let sum=0,h1=0x811c9dc5;
 const words=A.map(v=>v.word).sort((a,b)=>a-b);
 for(const w of words){sum+=w;h1=Math.imul(h1^w,16777619)>>>0;}
 return {sum,rolling32:h1};
}

function key(A){
 function encode(v,p,s){
  return "("+A[v].filter(([w])=>w!==p).map(([w,e])=>(s*e===1?"+":"-")+encode(w,v,s)).sort().join("")+")";
 }
 const n=A.length,d=A.map(e=>e.length),leaf=d.flatMap((x,i)=>x<=1?[i]:[]);
 let remain=n,start=0,end=leaf.length;
 while(remain>2){
  remain-=end-start;
  for(let j=start;j<end;j++){
   const v=leaf[j];
   for(const [u] of A[v])if(--d[u]===1)leaf.push(u);
  }
  start=end;end=leaf.length;
 }
 return leaf.slice(start,end).flatMap(v=>[encode(v,-1,1),encode(v,-1,-1)]).sort()[0];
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
function seats(A){ return census.seats(A); }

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
function cores(A,k){
 const seen=new Set();let cur=[1];
 for(let t=1;t<k;t++){
  const nxt=new Set();
  for(const M of cur)for(let i=0;i<A.length;i++)if(M>>i&1)for(const [j] of A[i])if(!(M>>j&1))nxt.add(M|(1<<j));
  cur=[...nxt];
 }
 return cur;
}
function modelWordsSeven(){
 const h=7, A=[], all=[], perms=[], P=[0,1,2,3,4,5,6], F=[];
 function walk(s,p){if(!s.length){perms.push(p);return;}for(const x of s)walk(s.filter(z=>z!==x),[...p,x]);}
 for(let v=0;v<h;v++)for(let w=v+1;w<h;w++)A.push([v,w]);
 const count=(x)=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 walk(P,[]);
 let mandatory=0;
 for(const [i,[v,w]] of A.entries()){if(w===v+1)mandatory|=1<<i;else F.push(i);}
 const inv=perms.map(p=>A.reduce((s,[v,w],i)=>s|(p.indexOf(v)>p.indexOf(w)?1<<i:0),0));
 for(let t=0;t<1<<F.length;t++){
  let D=mandatory;for(const [i,j] of F.entries())if(t>>i&1)D|=1<<j;
  const z=count(D);
  if(inv.some(q=>count(D^q)>z))continue;
  const N=P.map(()=>P.map(()=>0));A.forEach(([v,w],i)=>{N[v][w]=D>>i&1;N[w][v]=1-N[v][w];});all.push(N);
 }
 return {perms,all};
}

function decKey(A,M){
 function E(v,p){return (1+(M>>v&1))+"("+A[v].filter(([w])=>w!==p).map(([w,s])=>(s===1?"+":"-")+E(w,v)).sort().join("")+")";}
 return E(0,-1);
}
function prepareT(A,limit){
 const by=[], inverse=A.map(()=>({}));
 function needs(v,p){
  for(const [w] of A[v])if(w!==p){
   const B=branch(A,w,v);inverse[v][w]={n:B.length,u:seats(B)};
   needs(w,v);
  }
 }
 needs(0,-1);
 for(let k=1;k<=limit;k++){
  const seen=new Set();by[k]=[];
  for(const M of cores(A,k)){
   const key=decKey(A,M);if(seen.has(key))continue;seen.add(key);
   const vs=A.flatMap((_,v)=>M>>v&1?[v]:[]),edges=[],jobs=[[],[]];
   for(const [i,v] of vs.entries())for(const [w,s] of A[v]){
    if(M>>w&1){if(s===1)edges.push([i,vs.indexOf(w)]);}
    else{const {n,u}=inverse[v][w];jobs[s===-1?0:1].push({idx:i,n,u,t:2*(u-n)});}
   }
   by[k].push({vs,edges,jobs,mask:M});
  }
 }
 return by;
}
function refinedWidth(jobs,side,pos,D,full=true){
 const h=D.length;
 const J=jobs.map(({idx,n,u,t})=>{
  const a=pos[idx],offset=side===0?a:h-1-a;
  let c=0;
  if(side===0){for(let w=0;w<a;w++)c+=D[w][a];}
  else{for(let w=a+1;w<h;w++)c+=D[a][w];}
  return [t+(full?2*c-offset:offset),n];
 }).sort((a,b)=>b[0]-a[0]);
 let ans=0,run=0;for(const [t,n] of J){run+=n;ans=Math.max(ans,2*run+t-1);}return ans;
}
function verifyActual(a,C,ordered,independent,target=25){
 const {L,h,R,receipts}=C, A=a.A;
 if(L+h+R!==target||L<0||R<0||ordered.A.length!==receipts.length)throw Error('refined certificate size');
 const words=new Set(independent.all.map(S=>S.map(r=>r.join("")).join("")));
 let tested=0;
 for(const [i,D] of ordered.A.entries()){
  if(!words.delete(D.map(r=>r.join("")).join("")))throw Error('model order mismatch');
  const {core,pos}=receipts[i], M=new Map(core.map((v,j)=>[v,pos[j]]));
  if(M.size!==core.length||new Set(pos).size!==core.length||
     pos.some(p=>p<0||p>=h)||core.some(v=>v<0||v>=A.length))throw Error('not injection');
  let internal=0;
  for(const v of core)for(const [w,s] of A[v])if(M.has(w)&&s===1){
   if(!D[M.get(v)][M.get(w)])throw Error('refined core arc');
   internal++;
  }
  if(internal!==core.length-1)throw Error('not a connected subtree');
  let outside=new Set(A.map((_,v)=>v).filter(v=>!M.has(v))), jobs=[[],[]];
  while(outside.size){
   const U=new Set(), S=[outside.values().next().value];
   while(S.length){
    const v=S.pop();if(U.has(v))continue;U.add(v);
    for(const [w] of A[v])if(!M.has(w)&&!U.has(w))S.push(w);
   }
   const values=[...U], hit=[];
   for(const v of values){outside.delete(v);for(const [w,e] of A[v])if(M.has(w))hit.push({w,e});}
   if(hit.length!==1)throw Error('refined component attachment');
   const [{w,e}]=hit,z=M.get(w),n=values.length;
   const u=seats(values.map(v=>A[v].flatMap(([w,s])=>U.has(w)?[[values.indexOf(w),s]]:[])));
   const preceding=e===1;
   const d=preceding?z:h-1-z;
   const known=Array.from({length:d},(_,k)=>preceding?D[k][z]:D[z][z+1+k]).reduce((a,b)=>a+b,0);
   const side=preceding?0:1;
   const width=preceding?L:R;
   jobs[side].push({n,deadline:Math.floor((width+d+1)/2)-known-u+n});
  }
  for(const J of jobs){
   let placed=0;
   for(const {n,deadline} of J.sort((a,b)=>a.deadline-b.deadline)){
    placed+=n;if(placed>deadline)throw Error('refined actual feedback deadline');
   }
  }
  tested++;
 }
 if(words.size)throw Error('missing independently enumerated model');
 return tested;
}
function scout(A,h,patterns,target=31){
 const all=prepareT(A,h).filter(Boolean).flat().filter(K=>K.vs.length<=h&&K.vs.includes(0))
  .sort((a,b)=>b.vs.length-a.vs.length)
  .map(K=>({...K,rules:Array.from({length:K.vs.length},(_,i)=>K.edges.filter(([a,b])=>Math.max(a,b)===i))}));
 const saved=[], max=target-h, full=(1n<<BigInt(max+1))-1n;
 let live=full,count=0;
 for(const {word} of patterns){
  const X=inMasks(h,word);
  const dl=Array.from(X,(m,i)=>2*pop(m&((1<<i)-1))-i);
  const dr=Array.from(X,(m,i)=>h-1-i-2*pop(m>>>(i+1)));
  let cov=0n;
  function width(jobs,pos,d){
   const J=jobs.map(j=>[j.t+d[pos[j.idx]],j.n]).sort((a,b)=>b[0]-a[0]);
   let r=0,z=0;for(const [t,n] of J){r+=n;z=Math.max(z,2*r+t-1);}return z;
  }
  function take(K,pos){
   const L=width(K.jobs[0],pos,dl),R=width(K.jobs[1],pos,dr);
   if(L+R>max)return false;
   const m=((1n<<BigInt(max-R+1))-(1n<<BigInt(L)))&live;
   if((m&~cov)===0n)return false;
   cov|=m;return true;
  }
  for(const {K,pos} of saved){
   if(K.edges.every(([a,b])=>X[pos[b]]>>pos[a]&1))take(K,pos);
   if(cov===live)break;
  }
  if(cov!==live)for(const K of all){
   const pos=[],k=K.vs.length;
   function visit(i,used){
    if(i===k){if(take(K,pos))saved.push({K,pos:pos.slice()});return;}
    loop:for(let p=0;p<h&&cov!==live;p++){
     if(used>>p&1)continue;
     pos[i]=p;for(const [a,b] of K.rules[i])if(!(X[pos[b]]>>pos[a]&1))continue loop;
     visit(i+1,used|1<<p);
    }
   }
   visit(0,0);
   if(cov===live)break;
  }
  live&=cov;count++;
  if(!live)break;
 }

 let L=null;
 if(live){L=0;while((live>>BigInt(L)&1n)===0n)L++;}
 let checked=0;
 if(live){
  const R=target-h-L, matrices=[], receipts=[];
  for(const {word} of patterns){
   const X=inMasks(h,word);
   const D=Array.from({length:h},(_,u)=>Array.from({length:h},(_,v)=>X[v]>>u&1));
   const hit=saved.find(({K,pos})=>K.edges.every(([a,b])=>D[pos[a]][pos[b]])&&refinedWidth(K.jobs[0],0,pos,D)<=L&&refinedWidth(K.jobs[1],1,pos,D)<=R);
   if(!hit||!hit.K.vs.includes(0))throw Error("portfolio reconstruction");
   receipts.push({core:hit.K.vs,pos:hit.pos});
   matrices.push(D);
  }
  checked=verifyActual({A},{h,L,R,receipts},{A:matrices},{all:matrices},target);
 }
 return {h,count,live,L,cache:saved.length,checked};
}
function modelSets(last){
 let prior=[{word:0,dp:directDP(2,0)}];
 const all={};
 for(let h=3;h<=last;h++){const current=join(h,prior,h<last).result;checkIndependent(h,prior,current,true);all[h]=current;prior=current;}
 return all;
}
function task(x,models,hs,target){
 for(const h of hs){
  const r=scout(x.A,h,models[h],target);
  if(r.live)return {key:x.key,h,L:r.L,cache:r.cache,checked:r.checked};
 }
 return {key:x.key};
}
return {modelSets,task};})();

const [cap=7,k=3,quantity=2000]=process.argv.slice(2).map(Number);
if(!Number.isInteger(cap)||cap<2||cap>12||!Number.isInteger(k)||k<3||k>6)throw Error('cap=2..12 core width=3..6');
const by=[[],[{children:[],size:1}]],signs=[-1,1],groups=[new Map(),new Map()];
function* eachFrom(pool,n,k,i=0,path=[]){
 if(!n){if(!k)yield path.slice();return;}
 if(!k)return;
 for(let j=i;j<pool.length;j++){
  const x=pool[j];if(x.size*k>n)break;
  path.push(x);yield* eachFrom(pool,n-x.size,k-1,j,path);path.pop();
 }
}
function makeOrientations(parent,size){
 const pool=parent.flatMap(A=>A.flatMap(t=>signs.map(dir=>({t,size:t.size,dir}))));
 return (function*(){
  for(let q=1;q<size;q++)for(const ch of eachFrom(pool,size-1,q)){
   yield {children:ch,size};
  }
 })();
}
function adjacency(root,reverseOrder=false){
 return census.flatten((function walk(x){
  const child=x.children.map(y=>({dir:y.dir,children:walk(y.t)}));
  return reverseOrder?child.reverse():child;
 })(root));
}
function u(t){
 if(t.u===undefined)t.u=census.seats(adjacency(t));
 return t.u;
}
function cost(t){return t.size+','+u(t);}
function alternate(t,h){
 t.rad??=[];
 if(t.rad[h]!==undefined)return t.rad[h];
 return t.rad[h]='('+cost(t)+';'+t.children.map(({t:x,dir})=>(dir===1?'+':'-')+(h?alternate(x,h-1):'['+cost(x)+']')).sort().join('')+')';
}
function mono(t,s){
 t.spine??={};
 if(t.spine[s]!==undefined)return t.spine[s];
 return t.spine[s]='('+cost(t)+';'+t.children.map(({t:x,dir})=>(dir===1?'+':'-')+(dir===s?mono(x,s):'['+cost(x)+']')).sort().join('')+')';
}
function add(t){
 for(const [i,s] of signs.entries()){
  const a=mono(t,s)+'|'+alternate(t,k-2);
  const old=groups[i].get(a);
  if(old){old.count++;if(old.examples.length<(quantity?3:1))old.examples.push(t);}
  else groups[i].set(a,{count:1,examples:[t],size:t.size,dir:s});
 }
}
add(by[1][0]);
for(let n=2;n<=cap;n++){
 let c=0;
 for(const t of makeOrientations(by,n)){
  if(n<cap) (by[n]??=[]).push(t);
  add(t);c++;
 }
 console.error(JSON.stringify({size:n,types:c,negative:groups[0].size,positive:groups[1].size}));
}
const E=groups.map(M=>[...M.values()]);
const compressed=E.map(A=>Array.from({length:cap+1},(_,n)=>A.filter(a=>a.size===n).length));
const weighted=E.map(A=>Array.from({length:cap+1},(_,n)=>A.filter(a=>a.size===n).reduce((s,a)=>s+a.count,0)));
function prod(c,shift){
 const P=Array(12).fill(0);P[0]=1;
 for(let i=shift+1;i<c.length;i++)
 for(let j=0;j<c[i];j++)
 for(let r=i-shift;r<P.length;r++)P[r]+=P[r-i+shift];
 return P;
}
const N=25,D=12,T=47;
const inventory=(a,b)=>{const I=prod(a,1),O=prod(b,0);return I.map((_,i)=>I[11-i]*O[i]);};
const orbits=inventory(...compressed),counts=inventory(...weighted);
const sh=s=>E[s].sort((a,b)=>a.size-b.size);
const I=sh(0),O=sh(1);
let seed=92614351;
function random(q){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%q;}
const models=adaptive.modelSets(k);
function makeForest(pool,weight,shift){
 const where={};
 for(const q of pool)(where[q.size-shift]??=[]).push(q);
 function f(w){
  if(w===0)return [];
  const avail=Object.keys(where).map(Number).filter(z=>1<=z&&z<=w);
  if(!avail.length)throw Error('No forest');
  // Unit option always exists for cap>=2.
  const s=avail[random(avail.length)],X=where[s];
  return [X[random(X.length)],...f(w-s)];
 }
 return f(weight);
}
const branchLeaf=by[1][0];
const make=(i,o,choose,reverse=false)=>adjacency({children:[
 ...Array.from({length:D-i.length},()=>({dir:-1,t:branchLeaf})),
 ...i.map(g=>({dir:-1,t:choose(g)})),
 {dir:1,t:branchLeaf},...o.map(g=>({dir:1,t:choose(g)})),
]},reverse);
const checkedByT={};
let differingLiteral=0,directTotal=0,adaptiveTested=0,uniqueAdaptiveReceipts=0,truncatedMisses=0;
const bad=new Map();
for(let t=1;t<=12;t++){
 if(!counts[t-1])continue;
 const row=checkedByT[t]={controls:0,different:0,direct:0,adaptiveTested:0,adaptivePassed:0,misses:0};
 for(let x=0;x<quantity;x++){
  const draw=(pool,w,shift)=>{if(!w)return [];const high=Math.min(cap-shift,w),low=Math.max(1,w-high);const s=(w>high&&low<=high)?low+random(high-low+1):high; const rows=pool.filter(g=>g.size-shift===s);return [rows[random(rows.length)],...draw(pool,w-s,shift)];};
  const i=draw(I,12-t,1),o=draw(O,t-1,0);
  const A=make(i,o,g=>g.examples[0]);
  const B=make(i,o,g=>g.examples[random(g.examples.length)],true);
  const aKey=census.rootKey(A),bKey=census.rootKey(B);
  if(aKey!==bKey){differingLiteral++;row.different++;}
  const get=A=>{
   if(A.length!==N||census.maxOpposite(A)!==D)throw Error('shape escapes strict cohort');
   const need=census.needsAwayFromCenter(A), cert=census.minimumSpine(A,need,0);
   census.verifyCertificate(A,cert,need);
   return cert.best;
  };
  const a=get(A),b=get(B);
  if(a!==b)throw Error('different optimum obstructions under group signature');
  row.controls++;
  if(a<=T){directTotal++;row.direct++;continue;}
  adaptiveTested++;row.adaptiveTested++;
  // Compare all feasible exterior splits by testing the strongest lane width
  // available on each side; scout returns least split.
  const H=Array.from({length:k-2},(_,i)=>3+i);
  const g=adaptive.task({A,key:aKey},models,H,T),h=adaptive.task({A:B,key:bKey},models,H,T);
  if((g.h??0)!==(h.h??0)||g.L!==h.L||g.checked!==h.checked)throw Error('different adaptive verdict/least split under group signature');
  if(g.h){uniqueAdaptiveReceipts++;row.adaptivePassed++;}
  else{
   truncatedMisses++;row.misses++;
   if(!bad.has(aKey))bad.set(aKey,{A,key:aKey,t,bound:a});
  }
 }
}
console.log(JSON.stringify({cap,k,branchGroups:compressed,branchTypes:weighted,groupsByOutwardOrder:orbits,classesByOutwardOrder:counts,checkedByT,counts:counts.reduce((a,b)=>a+b,0),orbits:orbits.reduce((a,b)=>a+b,0),differingLiteral,directTotal,adaptiveTested,uniqueAdaptiveReceipts,truncatedMisses,misses:[...bad.values()]},null,2));
