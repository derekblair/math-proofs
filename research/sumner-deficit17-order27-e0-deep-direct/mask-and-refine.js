const masker=(replay)=>{let capture,rows;const receiver=r=>rows=r;const process={argv:["node","mask",...replay,"--residue"]};const console={log:v=>{const x=JSON.parse(v);if(x.result)capture=x;}};
// Exact directed-spine coverage for all orientation masks of each unlabeled tree.
const args=typeof process==="undefined"?[]:process.argv.slice(2);
const order=Number(args[0]||15),target=Number(args[1]||28);
const firstLeaf=Number(args[2]||6),lastLeaf=Number(args[3]||12);
const R=[0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,235381];
const U=[0,1,2,4,6,8,10,15,16,18,19,21,22,24,26,28,31];
const unroot=[0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320];
const tree=Array.from({length:order+1},()=>[]);
function grow(n,low,first,list,done){
 if(!n){done(list);return;}
 for(let b=low;b<=n;b++){
  const pool=tree[b];
  for(let i=b===low?first:0;i<pool.length;i++){
   list.push(pool[i]);
   grow(n-b,b,i,list,done);
   list.pop();
  }
 }
}
for(let b=1;b<=order;b++){
 grow(b-1,1,0,[],kids=>{
  let high=-1,second=-1;
  for(const a of kids){if(a.h>=high){second=high;high=a.h;}else if(a.h>second)second=a.h;}
  tree[b].push({kids:kids.slice(),h:high+1,oneCenter:high===second});
 });
 if(tree[b].length!==R[b])throw Error("Rooted skeleton mismatch at "+b);
}
const choices=[];
for(const a of tree[order])if(a.oneCenter)choices.push([a]);
for(let i=1;i*2<=order;i++)for(const [p,a] of tree[i].entries()){
 for(let q=i*2===order?p:0;q<tree[order-i].length;q++){
  const b=tree[order-i][q];
  if(a.h===b.h)choices.push([a,b]);
 }
}
if(choices.length!==unroot[order])throw Error("Unrooted skeleton mismatch "+choices.length);
function graph(choice){
 const A=[],edges=[];
 function edge(a,b){
  const bit=1<<edges.length;edges.push([a,b]);
  A[a].push({v:b,bit,out:true});A[b].push({v:a,bit,out:false});
 }
 function visit(a){
  const v=A.length;A.push([]);
  for(const k of a.kids){const z=visit(k);edge(v,z);}
  return v;
 }
 const a=visit(choice[0]);
 if(choice.length===2)edge(a,visit(choice[1]));
 return {A,edges};
}
function delta(n,leaf){
 if(n<=2)return 0;
 if(leaf===2)return Number([3,5,7].includes(n));
 let u=Math.min(U[n],Math.ceil((3*(n+leaf)-4)/2),4*n-2*leaf-4);
 if(leaf===3&&n>=5)u=Math.min(u,n+1);
 if(leaf>=n-2)u=Math.min(u,2*n-2);
 if(!Number.isInteger(u)||u<n)throw Error("Unusable capacity");
 return u-n;
}
function components(A){
 return A.map((arcs,blocked)=>arcs.map(({v})=>{
  let size=0,leaf=0;
  function walk(w,p){
   size++;leaf+=Number(A[w].length-Number(w===v)<=1);
   for(const {v:x} of A[w])if(x!==p)walk(x,w);
  }
  walk(v,blocked);
  return {size,d:delta(size,leaf)};
 }));
}
function candidates(A){
 const parts=components(A),all=[];
 for(let a=0;a<A.length;a++){
  const walk=(v,avoid,mask,want,path)=>{
   path.push(v);
   if(v>=a){
    let attach=0;
    const jobs=[],h=path.length,ids=path.reduce((z,w)=>z|1<<w,0);
    for(let i=0;i<h;i++)for(const [k,e] of A[path[i]].entries()){
     if(ids>>e.v&1)continue;
     attach|=e.bit;
     const {size,d}=parts[path[i]][k], correct=e.out?e.bit:0;
     jobs.push({bit:e.bit,correct,size,left:2*d+i,right:2*d+h-1-i});
    }
    const left=jobs.slice().sort((x,y)=>y.left-x.left);
    const right=jobs.slice().sort((x,y)=>y.right-x.right);
    const score=h*5+jobs.length-Math.max(0,...jobs.map(x=>x.size))*3;
    all.push({h,mask,want,attach,left,right,score});
   }
   for(const e of A[v])if(e.v!==avoid)walk(e.v,v,mask|e.bit,want|(e.out?e.bit:0),path);
   path.pop();
  };
  walk(a,-1,0,0,[]);
 }
 return all.sort((a,b)=>b.score-a.score);
}
function width(jobs,side,mask){
 let prefix=0,largest=0;
 for(const j of jobs){
  const out=(mask&j.bit)===j.correct;
  if(out!==(side==="right"))continue;
  prefix+=j.size;largest=Math.max(largest,2*prefix+j[side]-1);
 }
 return largest;
}
function test(A,keep){
 const full=(1<<(order-1))-1,half=1<<(order-2);
 const passed=new Uint8Array(half);
 let remain=half;
 for(const c of candidates(A)){
  const free=full^(c.mask|c.attach);
  for(let j=c.attach;;j=(j-1)&c.attach){
   if(c.h+width(c.left,"left",j)+width(c.right,"right",j)<=target){
    const fixed=c.want|j;
    for(let k=free;;k=(k-1)&free){
     const mask=fixed|k;
     const q=(mask&1?full^mask:mask)>>1;
     if(!passed[q]){
      passed[q]=1;
      if(--remain===0)return {remain,passed};
     }
     if(!k)break;
    }
   }
   if(!j)break;
  }
 }
 return {remain,passed:keep?passed:null};
}

function centerOf(A){
 const deg=A.map(x=>x.length),leaves=deg.flatMap((d,i)=>d===1?[i]:[]);
 let remaining=A.length,used=0,end=leaves.length;
 while(remaining>2){
  remaining-=end-used;
  for(let k=used;k<end;k++)for(const {v} of A[leaves[k]])if(--deg[v]===1)leaves.push(v);
  used=end;end=leaves.length;
 }
 return leaves.slice(used,end);
}
function census(A,cs,mask){
 function visit(v,p,sign){
  const kids=[];
  for(const e of A[v])if(e.v!==p){
   const direction=(((mask&e.bit)!==0)===e.out)===sign?"+":"-";
   const [word,count]=visit(e.v,v,sign);
   kids.push([direction+word,count]);
  }
  kids.sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0);
  let orbits=1,word="(",prev=null;
  for(const [k,c] of kids){word+=k;if(k!==prev)orbits+=c;prev=k;}
  return [word+")",orbits];
 }
 const [a,b]=cs;
 if(b===undefined){
  const [x,k]=visit(a,-1,true),[y]=visit(a,-1,false);
  return [x<y?x:y,k*(x===y?1:2)];
 }
 const [x,k]=visit(a,b,true),[y,l]=visit(b,a,true),[X]=visit(a,b,false),[Y]=visit(b,a,false);
 const e=A[a].find(e=>e.v===b),fp=(((mask&e.bit)!==0)===e.out)?"+":"-",fn=fp==="+"?"-":"+";
 const key=[x+fp+y,y+fn+x,X+fn+Y,Y+fp+X].sort()[0];
 return [key,(k+l)*(x===Y&&y===X?1:2)];
}
const result={},bad=[];let unresolved=0; const saveRows=args.includes('--residue');
for(let s=0;s<choices.length;s++){
 const {A,edges}=graph(choices[s]);
 const ell=A.filter(xs=>xs.length===1).length;
 if(ell<firstLeaf||ell>lastLeaf)continue;
 const r=result[ell]??={skeletons:0,rawReversalMasks:0,badMasks:0,badOrbits:0,badRootedWeight:0,lastSkeleton:null};
 r.skeletons++;r.rawReversalMasks+=1<<(order-2);
 const status=test(A,true);
 r.badMasks+=status.remain;
 if(!status.remain)continue;
 const seen=new Set();const cs=centerOf(A);
 for(let m=0;m<status.passed.length;m++)if(!status.passed[m]){
  const mask=m<<1,[word,weight]=census(A,cs,mask);
  if(!seen.has(word)){seen.add(word);r.badRootedWeight+=weight;if(saveRows)bad.push({ell,word,mask,edges,weight});}
 }
 r.badOrbits+=seen.size;unresolved+=seen.size;r.lastSkeleton=s;
}
console.log(JSON.stringify({order,target,result,unresolved}));
if(typeof receiver!=="undefined")receiver(bad);
if(typeof process!=="undefined"&&args.includes("--residue"))for(const row of bad)console.log(JSON.stringify(row));
return {result:capture,rows};};
const checker=()=>{const require=undefined;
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
 const starter=[0,1,2,4,6,8,10,15,16,18,19,21,22,24,26,28,31];
 let best=starter[n];
 if(best===undefined)throw Error("Outside the checked branch atlas");
 if(n<=2)return best;
 const leaf=A.filter(e=>e.length===1).length;
 if(leaf===2){
  const anti=A.every(e=>e.length!==2||e[0][1]===e[1][1]);
  return n+Number(anti&&[3,5,7].includes(n));
 }
 best=Math.min(best,Math.ceil(1.5*(n+leaf)-2),4*n-2*leaf-4);
 if(n>=5&&leaf===3)best=Math.min(best,n+1);
 if(n-leaf===2||n-leaf===1)best=Math.min(best,2*n-2);
 if(n-leaf===1){
  const pivot=A.find(e=>e.length===n-1);
  if(pivot.some(([,s])=>s===1)&&pivot.some(([,s])=>s===-1))best=Math.min(best,2*n-3);
 }
 return best;
}
function seats(A){
 const raw=seatsRaw(A);
 if(A.length<4||raw===A.length)return raw;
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
 let cur=A.map((_,v)=>1<<v);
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
 for(const [v,arcs] of A.entries())for(const [w] of arcs){
  const B=branch(A,w,v);
  inverse[v][w]={n:B.length,u:seats(B)};
 }
 let all=A.map((_,i)=>1<<i);
 for(let k=1;k<=limit;k++){
  const seen=new Set();by[k]=[];
  for(const M of all){
   const key=decKey(A,M);if(seen.has(key))continue;seen.add(key);
   const vs=A.flatMap((_,v)=>M>>v&1?[v]:[]),edges=[],jobs=[[],[]];
   for(const [i,v] of vs.entries())for(const [w,s] of A[v]){
    if(M>>w&1){if(s===1)edges.push([i,vs.indexOf(w)]);}
    else{const {n,u}=inverse[v][w];jobs[s===-1?0:1].push({idx:i,n,u,t:2*(u-n)});}
   }
   by[k].push({vs,edges,jobs,mask:M});
  }
  if(k<limit){
   const nxt=new Set();
   for(const M of all)for(let i=0;i<A.length;i++)if(M>>i&1)for(const [j] of A[i])if(!(M>>j&1))nxt.add(M|(1<<j));
   all=[...nxt];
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
 const all=prepareT(A,h).filter(Boolean).flat().filter(K=>K.vs.length<=h)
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
   if(!hit)throw Error("portfolio reconstruction");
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
return {modelSets,task,seats};})();

function adjacency(row){
 const n=row.edges.length+1;
 const A=Array.from({length:n},()=>[]);
 for(const [i,[u,v]] of row.edges.entries()){
  const d=row.mask>>i&1?1:-1;
  A[u].push([v,d]);A[v].push([u,-d]);
 }
 return A;
}
function refine(rows,target=28,heights=[3,4,5,6]){
 const models=adaptive.modelSets(heights.at(-1)),counts={},byLeaf={},unresolved=[],direct=[];
 let comparisons=0;
 for(const row of rows){
  const A=adjacency(row),cap=adaptive.seats(A), ell=row.ell;
  const hist=byLeaf[ell]??={direct:0,adaptive:0,unresolved:0};
  if(cap<=target){hist.direct++;direct.push({word:row.word,cap});continue;}
  const r=adaptive.task({A,key:row.word},models,heights,target);
  if(r.h){hist.adaptive++;counts[r.h]=(counts[r.h]||0)+1;comparisons+=r.checked;}
  else{hist.unresolved++;unresolved.push(row);}
 }
 return {target,total:rows.length,byLeaf,counts,comparisons,direct:direct.length,unresolved};
}
if(typeof require!=="undefined"){
 const fs=require("node:fs"),args=process.argv.slice(2);
 const rows=fs.readFileSync(0,"utf8").trim().split(/\r?\n/).filter(Boolean).map(JSON.parse).filter(row=>row.edges);
 const out=refine(rows,Number(args[0]||28),args.includes("--wide")?[3,4,5,6,7,8]:[3,4,5,6]);
 console.log(JSON.stringify(out));
 if(out.unresolved.length)process.exitCode=1;
}
return refine;};

const refine=checker();
for(const [order,host,first,last] of [[10,17,2,9],[11,19,7,10]]){
 const inpt=masker([order,host,first,last]);
 console.log(JSON.stringify({order,host,mask:inpt.result})); 
 const out=refine(inpt.rows,host,[3,4,5,6,7]);
 console.log(JSON.stringify({order,host,...out}));
}
