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
 let best=Math.min(Math.ceil((18*n-23)/7),[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26,28][n]??Infinity),leaf=A.filter(e=>e.length===1).length;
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
 if(A.length<4||A.length>11||raw===A.length)return raw;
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
function cores(A,k){
 // Attachment-leaf permutations of each sign fix all other vertices.
 // In each orbit of a core, take only the initial segment of those leaves.
 const prev=new Int8Array(A.length);prev.fill(-1);
 const last=new Map();
 for(const [v,d] of A[0])if(A[v].length===1){
  if(last.has(d))prev[v]=last.get(d);
  last.set(d,v);
 }
 let cur=[1];
 for(let t=1;t<k;t++){
  const nxt=new Set();
  for(const M of cur)for(let i=0;i<A.length;i++)if(M>>i&1)
   for(const [j] of A[i])if(!(M>>j&1)&&(prev[j]<0||(M>>prev[j]&1)))nxt.add(M|(1<<j));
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
  if(!M.has(0)) throw Error("fixed adaptive core omitted qualifying center p");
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
// Expand only the signed rooted types belonging to rejected grouped profiles.
function soleWords(records,receive){
 const root=[[],[{word:"()",leaf:1}]];
 function forest(order,pool,first,items,visit){
  if(!order){visit(items);return;}
  for(let j=first;j<pool.length;j++){
   const x=pool[j];if(x.b>order)break;
   items.push(x);
   forest(order-x.b,pool,j,items,visit);
   items.pop();
  }
 }
 for(let n=2;n<=9;n++){
  const pool=root.flatMap((bin,b)=>bin.flatMap(x=>[{b,word:"+"+x.word,leaf:x.leaf},{b,word:"-"+x.word,leaf:x.leaf}]));
  const options=[];
  forest(n-1,pool,0,[],s=>options.push({word:"("+s.map(x=>x.word).sort().join("")+")",leaf:s.reduce((a,x)=>a+x.leaf,0)}));
  if(options.length!==[0,1,2,7,26,107,458,2058,9498,44947][n]||new Set(options.map(x=>x.word)).size!==options.length)throw Error("Signed rooted inventory");
  root.push(options);
 }
 const negativePool=root.flatMap((bin,b)=>bin.map(x=>({b,word:"-"+x.word,leaf:x.leaf})));
 const memoNeg=new Map(),memo=new Map();
 function negative(n,leaf){
  if(n>9)throw Error("Need a larger leaf-attached negative catalogue");
  const k=n+","+leaf;
  if(!memoNeg.has(k)){
   const results=[];
   forest(n,negativePool,0,[],xs=>{
    if(xs.reduce((a,x)=>a+x.leaf,0)===leaf)results.push(xs.map(x=>x.word));
   });
   memoNeg.set(k,results);
  }
  return memoNeg.get(k);
 }
 function legacy(b,l){
  const U=[0,1,2,4,6,8,10,15,17,19,20,22,23,24,26];
  let u=U[b];
  if(b>=3){
   if(l===2)u=b+Number([3,5,7].includes(b));
   else{
    u=Math.min(u,Math.ceil((3*(b+l)-4)/2),4*b-2*l-4);
    if(l===3&&b>=5)u=Math.min(u,b+1);
    if(l>=b-2)u=Math.min(u,2*b-2);
   }
  }
  return u-b;
 }
 function variants(B){
  if(memo.has(B.id))return memo.get(B.id);
  if(B.b===1){memo.set(B.id,["()"]);return ["()"];}
  const n=B.b-1-B.pos.reduce((a,x)=>a+x.b,0),leaf=B.l-B.pos.reduce((a,x)=>a+x.l,0);
  const minus=negative(n,leaf).filter(s=>legacy(B.b,B.l+Number(s.length+B.pos.length===1))===B.d);
  const pos=[];
  for(const x of B.pos){
   const z=pos.at(-1);
   if(z?.node.id===x.id)z.count++;else pos.push({node:x,count:1});
  }
  const words=[];
  function plus(j,stash){
   if(j===pos.length){
    for(const W of minus)words.push("("+[...stash,...W].sort().join("")+")");
    return;
   }
   const {node,count}=pos[j],bins=variants(node);
   function choose(k,i){
    if(!k){plus(j+1,stash);return;}
    for(let z=i;z<bins.length;z++){
     stash.push("+"+bins[z]);choose(k-1,z);stash.pop();
    }
   }
   choose(count,0);
  }
  plus(0,[]);
  if(words.length!==B.c||new Set(words).size!==words.length)throw Error("Literal grouped count at "+B.id+" got "+words.length+" expected "+B.c);
  memo.set(B.id,words);
  return words;
 }
 const joined=new Set();
 for(const {forest,count} of records)if(forest.length===1&&forest[0].b===14){
  const W=variants(forest[0]);
  if(W.length!==count)throw Error("Sole forest multiplicity");
  for(const word of W){
   if(joined.has(word))throw Error("Repeated signed branch word");
   joined.add(word);receive(word);
  }
 }
 return {joined:joined.size,cachedTypes:memo.size};
}

function parse(word){
 const A=[];let i=0;function go(v,s){
  const w=A.length;A.push([]);
  if(v>=0){A[v].push([w,s]);A[w].push([v,-s]);}
  if(word[i++]!=="(")throw Error("Bad left delim");
  while(word[i]==="+"||word[i]==="-")go(w,word[i++]==="+"?1:-1);
  if(word[i++]!==")")throw Error("Bad right delim");
 }
 go(-1,0);
 if(i!==word.length)throw Error("Trailing word");
 return A;
}
function verify(records,target=53,depths=[3,4,5,6]){
 const d=(target-29)/2;
 const bodyEnd="-()".repeat(d)+")";
 const models=adaptive.modelSets(depths.at(-1));
 const hist={},failed=[];
 let count=0,comparison=0,hash=2166136261;
 const roster=soleWords(records,key=>{
  if(!Number.isInteger(d)||key.length!==41)throw Error("Bad sole word or host");
  const body="(+()+"+key+bodyEnd, A=parse(body);
  if(A.length!==d+16||A[0].filter(([,s])=>s===-1).length!==d)throw Error("Wrong outer host object");
  const r=adaptive.task({A,key:body},models,depths,target);
  count++;
  for(const c of key){hash^=c.charCodeAt(0);hash=Math.imul(hash,16777619);}
  if(r.h){hist[r.h]=(hist[r.h]||0)+1;comparison+=r.checked;}
  else failed.push(key);
  if(count%10000===0&&typeof status!=="undefined")status({host:target,count,comparison,failed:failed.length,hist});
 });
 if(count!==100879||roster.joined!==count)throw Error("Wrong remaining normalized count");
 return {target,count,comparison,hist,hash:(hash>>>0).toString(16),failed};
}
function wider(keys,target=53,depth=7){
 const d=(target-29)/2, end="-()".repeat(d)+")";
 const patterns=adaptive.modelSets(depth),failed=[],widths={};
 let comparisons=0;
 for(const key of keys){
  const W="(+()+"+key+end;
  const cert=adaptive.task({A:parse(W),key:W},patterns,[depth],target);
  if(!cert.h){failed.push(key);continue;}
  widths[cert.h]=(widths[cert.h]||0)+1;
  comparisons+=cert.checked;
 }
 return {target,total:keys.length,comparisons,widths,failed};
}
if(typeof require!=="undefined"){
 const fs=require("node:fs"),args=process.argv.slice(2);
 const input=JSON.parse(fs.readFileSync(0,"utf8"));
 const host=Number(args[0]||53);
 const result=args.includes("--wider")?wider(input,host,Number(args[1]||7)):verify(input,host);
 console.log(JSON.stringify(result));
}