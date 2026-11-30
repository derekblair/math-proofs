// Fallback and witness verification for petersen-eight-replay-2026-11-30.js.
function compose8(A,B,r){
 const Q=Array(2*r).fill(-1);
 let middle=0, expected=0;
 for(let i=0;i<r;i++){
  if((A[i]>=0)!==(B[r+i]>=0))throw Error("different joining mask");
  if(B[r+i]>=0)expected|=1<<i;
 }
 for(let u=0;u<2*r;u++){
  if(Q[u]>=0)continue;
  let v=(u<r?B:A)[u], useB=u<r;
  if(v<0)continue;
  while(useB?v>=r:v<r){
   const i=useB?v-r:v,bit=1<<i;
   if(middle&bit)throw Error("double traversal in walking from exterior");
   middle|=bit;
   v=useB?A[i]:B[r+i];useB=!useB;
  }
  if((u===v)||Q[v]>=0)throw Error("invalid composition");
  Q[u]=v;Q[v]=u;
 }
 return middle===expected?Q:null;
}
function exactChunks(data,k,nblocks,minLeft,maxLeft){
 const r=k+1,W=1<<r, arcs=Array.from({length:W},()=>[]);
 for(const group of data.rows)arcs[group.left].push(group);
 const out={direct:0,rank:0,closed:0,failed:0,peak:0,checks:0,words:[],fail:[]};
 for(let left=minLeft;left<maxLeft;left++){
  const desired=arcs[left].filter(x=>!x.cases[0].using);
  if(!desired.length)continue;
  const reachable=[new Uint8Array(W)];
  for(const G of desired)reachable[0][G.right]=1;
  for(let d=1;d<=nblocks;d++){
   const row=new Uint8Array(W);
   for(let m=0;m<W;m++)if(arcs[m].some(G=>reachable[d-1][G.right]))row[m]=1;
   reachable.push(row);
  }
  const A0=start(k,left,0);
  let layer=new Map([[left,new Map([[statekey(A0),[A0,""]]])]]);
  for(let d=nblocks;d>0;d--){
   const following=new Map;
   for(const [middle,states] of layer)for(const arc of arcs[middle]){
    if(!reachable[d-1][arc.right])continue;
    if(!following.has(arc.right))following.set(arc.right,new Map);
    const dest=following.get(arc.right), B=arc.cases[0].M, tail=arc.cases[0].word;
    for(const [A,head] of states.values()){
     const Q=compose8(A,B,r);if(!Q)continue;
     const key=statekey(Q);if(!dest.has(key))dest.set(key,[Q,head+tail]);
    }
   }
   layer=following;
   out.peak=Math.max(out.peak,[...layer.values()].reduce((a,x)=>a+x.size,0));
  }
  for(const group of desired){
   const target=group.cases[0].M,x=layer.get(group.right)??new Map;
   const arr=[...x.values()].map(([M,word])=>({M,word}));
   let chosen,how;
   if(x.has(statekey(target))){chosen=[arr.findIndex(a=>statekey(a.M)===statekey(target))];how="direct";}
   else {
    const a=group.active;
    if(arr.length)chosen=spanningSubset(restrictMatching(target,a),arr.map(v=>restrictMatching(v.M,a)));
    if(chosen)how="rank";
    else {
     const c=closedCover(group,arr);out.checks+=c.checks;
     if(c.ok){chosen=c.chosen;how="closed";}
     else {out.failed++;out.fail.push([left,group.right,group.active.length,arr.length,c.missed]);continue;}
    }
   }
   out[how]++;
   const words=chosen.map(i=>arr[i]);
   for(const {M,word} of words){
    const m=literalStrip(k,nblocks*k,left,word.split("").map(Number));
    if(!m||statekey(m)!==statekey(M))throw Error("literal chunk replay failed");
   }
   out.words.push({left,right:group.right,how,words});
  }
 }
 return out;
}

function verifyEightProof(data){
 const cert={direct:0,rank:0,closed:0,missing:0,coverWords:0},k=8,L=80;
 const groups=new Map;
 for(const group of data.rows){
  if(!groups.has(group.left))groups.set(group.left,new Set);
  const c=group.cases[0],old=literalStrip(k,k,group.left,c.word.split("").map(Number));
  if(!old||statekey(old)!==statekey(c.M))throw Error("bad short word");
  groups.get(group.left).add(statekey(c.M));
  if(!c.using){cert.missing++;continue;}
  const words=c.using.map(i=>group.arr[i]);
  for(const w of words){
   const actual=literalStrip(k,L,group.left,w.word.split("").map(Number));
   if(!actual||statekey(actual)!==statekey(w.M))throw Error("bad long word");
   if(w.M.some((x,i)=>(x>=0)!==(old[i]>=0)))throw Error("different active support");
   cert.coverWords++;
  }
  if(words.length===1&&statekey(words[0].M)===statekey(old)){cert.direct++;continue;}
  const v=project(restrictMatching(old,group.active));
  const candidates=words.map(w=>project(restrictMatching(w.M,group.active)));
  if(candidates.reduce((a,b)=>a^b,0n)===v){cert.rank++;continue;}
  if(!closedCover(group,words).ok)throw Error("missing exterior support");
  cert.closed++;
 }
 for(let mask=0;mask<512;mask++){
  let A=new Set([statekey(start(k,mask,0))]);
  for(let l=0;l<k;l++){
   const B=new Set;
   for(const key of A)for(const M of next(unkey(key),k))B.add(statekey(M));
   A=B;
  }
  const B=groups.get(mask)??new Set;
  if(A.size!==B.size||[...A].some(x=>!B.has(x)))throw Error("short signature completeness");
 }
 return cert;
}
