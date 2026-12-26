// Exact directed-spine coverage for all orientation masks of each unlabeled tree.
const args=typeof process==="undefined"?[]:process.argv.slice(2);
const order=Number(args[0]||15),target=Number(args[1]||28);
const firstLeaf=Number(args[2]||6),lastLeaf=Number(args[3]||12);
const R=[0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811];
const U=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26];
const unroot=[0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741];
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