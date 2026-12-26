// Search functions. Driver in petersen-eight-replay-2026-11-30.js.
function groupsFor(k,l){
 const r=k+1, groups=[];
 for(let left=0;left<1<<r;left++){
  const byRight=new Map;
  for(let bits=0;bits<1<<l;bits++){
   let pending=left,word=[];
   for(let i=0;i<l;i++){
    const s=bits>>i&1, b=2-(pending&1)-s, y=2-(pending>>1&1)-s;
    if(b<0||b>1||y<0||y>1)break;
    word.push(b+2*y+4*s);pending=b|((pending>>1)&~1)|(y<<k);
   }
   if(word.length!==l)continue;
   const M=literalStrip(k,l,left,word);
   if(!M)continue;
   if(!byRight.has(pending))byRight.set(pending,new Map);
   byRight.get(pending).set(statekey(M),{M,word:word.join("")});
  }
  for(const [right,old] of byRight)groups.push({left,right,old:[...old.values()]});
 }
 return groups;
}
function sampler(k,L){
 const r=k+1, W=1<<r, transitions=Array.from({length:W},(_,m)=>{
  const row=[];
  for(const s of [0,1]){
   const b=2-(m&1)-s,y=2-(m>>1&1)-s;
   if(0<=b&&b<=1&&0<=y&&y<=1)row.push([b|((m>>1)&~1)|(y<<k),b+2*y+4*s]);
  }
  return row;
 });
 let seed=1797241;
 function random(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)/4294967296;}
 const counts=new Map;
 function distribution(right){
  if(counts.has(right))return counts.get(right);
  const D=[new Float64Array(W)];D[0][right]=1;
  for(let t=1;t<=L;t++){
   D[t]=new Float64Array(W);
   for(let m=0;m<W;m++)for(const [n] of transitions[m])D[t][m]+=D[t-1][n];
  }
  counts.set(right,D);
  return D;
 }
 return function draw(left,right){
  const D=distribution(right);if(!D[L][left])return null;
  let current=left,word=[];
  for(let i=L;i>0;i--){
   let p=random()*D[i][current];
   for(const [n,code] of transitions[current]){
    p-=D[i-1][n];
    if(p<0){current=n;word.push(code);break;}
   }
   if(word.length!==L-i+1)throw Error("sample did not choose transition");
  }
  if(current!==right)throw Error("sample ended at wrong right mask");
  return word;
 };
}
function samplePump(k,l,L,cap){
 const groups=groupsFor(k,l), draw=sampler(k,L), count={direct:0,rank:0,unresolved:0,groups:groups.length,old:0,trials:0};
 const rows=[];
 for(const {left,right,old} of groups){
   count.old+=old.length;
   const active=old[0].M.map((v,i)=>v>=0?i:-1).filter(i=>i>=0);
   const found=new Map;
   let unresolved=old.slice();
   for(let i=0;i<cap;i++){
    count.trials++;
    const word=draw(left,right);if(!word)break;
    const M=literalStrip(k,L,left,word);
    if(M)found.set(statekey(M),{M,word:word.join("")});
    if((i+1)%128===0&&found.size){
     const newRows=[...found.values()].map(x=>restrictMatching(x.M,active));
     unresolved=old.filter(x=>!found.has(statekey(x.M))&&!spanningSubset(restrictMatching(x.M,active),newRows));
     if(!unresolved.length)break;
    }
   }
   const arr=[...found.values()];
   const compact=arr.map(x=>restrictMatching(x.M,active)), cases=[];
   for(const x of old){
    if(found.has(statekey(x.M))){count.direct++;cases.push({...x,using:[arr.findIndex(a=>statekey(a.M)===statekey(x.M))]});continue;}
    const indices=spanningSubset(restrictMatching(x.M,active),compact);
    if(indices){count.rank++;cases.push({...x,using:indices});}
    else {count.unresolved++;cases.push({...x,using:null});}
   }
   rows.push({left,right,arr,cases,active});
 }
 return {count,rows};
}

function closedCover(group,arr){
 const active=group.active,old=restrictMatching(group.cases[0].M,active);
 const candidates=arr.map(x=>restrictMatching(x.M,active));
 const pairs=old.map((v,i)=>[i,v]).filter(([u,v])=>u<v);
 const [start,first]=pairs[0], E=Array(old.length).fill(-1), chosen=[];
 let missed=null,checks=0;
 function go(last,used){
  if(used===(1<<pairs.length)-1){
   E[start]=last;E[last]=start;
   checks++;
   if(!chosen.some(i=>makesCycle(candidates[i],E))){
    const j=candidates.findIndex(q=>makesCycle(q,E));
    if(j<0){missed=E.slice();return;}
    chosen.push(j);
   }
   return;
  }
  for(let i=1;i<pairs.length&&!missed;i++)if(!(used>>i&1))for(const a of [0,1]){
   const first=pairs[i][a],end=pairs[i][1-a];
   E[last]=first;E[first]=last;go(end,used|1<<i);
   if(missed)break;
  }
 }
 go(first,1);
 return {ok:missed===null,checks,chosen,missed};
}
function resolve(data){
 const result={closed:0,still:0,checks:0,hist:{},fail:[]};
 for(const group of data.rows){
   if(group.cases[0].using)continue;
   const c=closedCover(group,group.arr);
   result.checks+=c.checks;
   if(c.ok){group.cases[0].using=c.chosen;group.cases[0].by="closed";result.closed++;}
   else {result.still++;const t=group.active.length;result.hist[t]=(result.hist[t]??0)+1;result.fail.push([group.left,group.right,t,group.arr.length,c.missed]);}
 }
 return result;
}
