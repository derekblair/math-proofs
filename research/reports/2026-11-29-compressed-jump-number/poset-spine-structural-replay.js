'use strict';
const assert=require('node:assert/strict');
let seed=20261129;
const rand=m=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%m);

function count(pre,w){
  const q=w.length, memo=new Map();
  function go(x){
    const key=x.join(',');
    if(memo.has(key))return memo.get(key);
    if(x.every((k,i)=>k===w[i]))return 1n;
    let ans=0n;
    for(let i=0;i<q;i++) if(x[i]<w[i]&&pre[i].every(j=>x[j]===w[j])){
      x[i]++;ans+=go(x);x[i]--;
    }
    memo.set(key,ans);
    return ans;
  }
  return go(w.map(()=>0));
}
function quotient(R, groups){
  const rel=(i,j)=>R[i][j]?1:R[j][i]?-1:0;
  return groups.map(B=>groups.flatMap((A,i)=>{
    if(A===B)return [];
    const d=rel(A[0],B[0]);
    for(const a of A)for(const b of B)assert.equal(rel(a,b),d);
    return d===1?[i]:[];
  }));
}
let partial=0, joined=0, removed=0, cases=0;
for(let f=0;f<660;f++){
  const q=3+rand(6), R=Array.from({length:q},()=>Array(q).fill(false));
  const kind=f%4;
  for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)
    R[i][j]=kind===0 ? rand(9)<2 : kind===1 ? rand(9)<5 : kind===2 ? rand(9)<8 : Math.floor(i/3)<Math.floor(j/3);
  for(let k=0;k<q;k++)for(let i=0;i<q;i++)for(let j=0;j<q;j++)
    R[i][j] ||= R[i][k]&&R[k][j];
  const w=Array.from({length:q},()=>1+rand(3)), full=Array.from({length:q},(_,i)=>i);
  const S=full.filter(i=>rand(7)<2);
  let todo=full.filter(i=>!S.includes(i)), comps=[];
  while(todo.length){
    const cur=[todo.shift()];
    for(let k=0;k<cur.length;k++){
      const a=cur[k];
      for(let j=todo.length-1;j>=0;j--)if(!R[a][todo[j]]&&!R[todo[j]][a])
        cur.push(...todo.splice(j,1));
    }
    cur.sort((a,b)=>a-b);comps.push(cur);
  }
  for(let i=0;i<comps.length;i++)for(let j=i+1;j<comps.length;j++)
    for(const a of comps[i])for(const b of comps[j])assert(R[a][b]);
  const c=Math.max(0,...comps.map(x=>x.length)), h=S.length;
  const signature=v=>S.map(s=>R[v][s]?1:R[s][v]?-1:0).join(',');
  let cut=0;
  const groups=S.map(x=>[x]), spans=[];
  for(const comp of comps){
    const sig=signature(comp[0]);
    if(!comp.every(v=>signature(v)===sig)){
      partial++;cut++; for(const v of comp)spans.push({group:[v],internal:1n,blocked:true}); continue;
    }
    const fct=count(quotient(R,comp.map(v=>[v])),comp.map(v=>w[v]));
    const prev=spans.at(-1);
    if(prev&&!prev.blocked&&prev.sig===sig){ prev.group.push(...comp);prev.internal*=fct;joined++; }
    else spans.push({group:[...comp],internal:fct,sig,blocked:false});
  }
  assert(cut<=2*h);
  const factor=spans.reduce((v,t)=>v*t.internal,1n);
  groups.push(...spans.map(t=>t.group));
  assert(groups.length<=2*h*c+5*h+1);
  if(c<=1)assert(groups.length<=3*h+1);
  const ans=factor*count(quotient(R,groups),groups.map(g=>g.reduce((s,v)=>s+w[v],0)));
  assert.equal(ans,count(quotient(R,full.map(v=>[v])),w));
  cases++;removed+=q-groups.length;
}
assert(partial>70&&joined>70&&removed>200);
console.log({cases,partial,mergedAcrossComponents:joined,removedTypes:removed});
