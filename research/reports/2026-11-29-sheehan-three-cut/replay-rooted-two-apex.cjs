'use strict';
console.log((() => {
  let seed=0x91387743; function rnd(m){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m}
  const edge=(x,y,n)=>Math.min(x,y)*n+Math.max(x,y);
  const insist=(b,m)=>{if(!b)throw Error(m)};
  function groups(n){
    for(let tries=0;tries<10000;tries++){
      const p=Array.from({length:n},(_,i)=>i);
      for(let j=n-1;j>0;j--){const k=rnd(j+1);[p[j],p[k]]=[p[k],p[j]];}
      const t=Array.from({length:n/3},(_,i)=>p.slice(3*i,3*i+3));
      if(t.every(g=>g.every((a,i)=>g.every((b,j)=>i===j||[1,n-1].every(k=>(a-b+n)%n!==k)))))return t;
    }throw Error('triangle sampling');
  }
  function treeSplit(E,N,deg,visit){
    const A=Array(N).fill(0),cnt=Array(N).fill(0),mark=new Uint8Array(E.length);
    for(const [u,v] of E){A[u]++;A[v]++;}
    const full=(1<<N)-1;
    function connected(color){
      let mask=1,old=0;
      while(old!==mask){old=mask;for(let i=0;i<E.length;i++)if(mark[i]===color){
        const [u,v]=E[i],b=(1<<u)|(1<<v);if(mask&b)mask|=b;
      }}
      return mask===full;
    }
    function go(i){
      if(i===E.length){
        if(connected(1)&&connected(0))visit(mark);
        return;
      }
      const [u,v]=E[i];A[u]--;A[v]--;
      for(let r=0;r<=1;r++){
        if(cnt[u]+r>deg[u]||cnt[v]+r>deg[v]||cnt[u]+r+A[u]<deg[u]||cnt[v]+r+A[v]<deg[v])continue;
        mark[i]=r;cnt[u]+=r;cnt[v]+=r;go(i+1);cnt[u]-=r;cnt[v]-=r;
      }
      A[u]++;A[v]++;
    }
    go(0);
  }
  function cc(S,n){
    const A=Array.from({length:n},()=>[]);
    for(const [u,v] of S){A[u].push(v);A[v].push(u);}
    const roots=[],seen=new Set();
    for(let u=0;u<n;u++)if(!seen.has(u)){
      const C=[u];seen.add(u);
      for(let i=0;i<C.length;i++)for(const v of A[C[i]])if(!seen.has(v)){seen.add(v);C.push(v);}
      roots.push(C.filter(x=>A[x].length<=1).sort((a,b)=>a-b));
    }
    return {roots,A};
  }
  let instances=0,splits=0,redBridge=0,blueBridge=0,plant=0;
  for(const n of [9,12])for(let trial=0;trial<6;trial++){
    const T=groups(n),block=T.find(g=>g.includes(0)),others=T.filter(g=>g!==block);
    const red=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
    const blue=T.flatMap(g=>g.map((x,i)=>[x,g[(i+1)%3]]));
    const s=0,a=n,b=n+1;
    for(const r of [1,n-1])for(const w of block.filter(v=>v!==s)){
      const cuts=others.map(g=>g.filter(x=>x!==r).slice(0,2));
      const del=new Set([[s,r],[s,w],...cuts].map(([u,v])=>edge(u,v,n)));
      const core=[...red,...blue].filter(([u,v])=>!del.has(edge(u,v,n)));
      for(let m=0;m<1<<cuts.length;m++){
        const attach=cuts.map((p,i)=>p[m>>i&1]);
        const cap=[[a,b],[a,r],[a,w],[b,s],...attach.map(y=>[b,y])];
        const E=[...cap,...core],D=Array(n+2).fill(2);D[s]=1;D[b]=1;
        let total=0,planted=0;
        treeSplit(E,n+2,D,Z=>{
          total++;splits++;
          const chosen=core.filter((_,i)=>Z[i+cap.length]);
          const {roots,A}=cc(chosen,n);
          if(Z[0]){
            redBridge++;const z=Z[1]?r:w;
            insist(roots.length===1&&roots[0].length===2&&roots[0].includes(s)&&roots[0].includes(z),'full path');
            const cycle=chosen.concat([[s,z]]),c=cc(cycle,n);
            insist(c.roots.length===1&&c.A.every(a=>a.length===2),'literal alternate lift');
            if(cycle.every(([x,y])=>red.some(([u,v])=>edge(x,y,n)===edge(u,v,n))))planted++;
          }else{
            blueBridge++;
            const z=cap.findIndex((e,i)=>i>=3&&Z[i]);
            insist(z>=4,'s cannot be red attachment at b');
            const y=cap[z][1];
            insist(roots.length===2&&roots.some(c=>c.includes(s)&&(c.includes(r)||c.includes(w)))&&roots.some(c=>c.includes(y)&&(c.includes(r)||c.includes(w))),'cross paths');
          }
        });
        insist(total%2===0&&planted===1,'exact pair-tree parity or planted multiplicity');
        plant+=planted;instances++;
      }
    }
  }
  return {instances,splits,redBridge,blueBridge,plant};
})());
console.log((() => {
let pairsTested=0;const results=[];
for(let k=3;k<=12;k++){
 const P=Array.from({length:k},(_,i)=>[2*i,2*i+1]),a=3,X=0,Y=1;
 const hubs=new Map([[0,X],[1,Y]]);
 for(let i=1;i<k;i++)hubs.set(2*i,i===2?X:Y);
 const untouched=Array.from({length:2*k},(_,i)=>i).filter(v=>!hubs.has(v));
 function finish(paths,link){
   const nodes=2+paths.length,E=link?[[0,1]]:[];
   for(let i=0;i<paths.length;i++)for(const v of paths[i])if(hubs.has(v))E.push([i+2,hubs.get(v)]);
   if(E.length!==nodes-1)return false;
   const seen=new Set([0]);
   let old=0;while(old!==seen.size){old=seen.size;for(const [u,v] of E)if(seen.has(u)||seen.has(v)){seen.add(u);seen.add(v)}}
   return seen.size===nodes;
 }
 let accepted=0;
 for(let u=0;u<2*k;u++)for(let v=u+1;v<2*k;v++){
  if((u>>1)===(v>>1))continue;pairsTested++;
  const B=P.filter(([x])=>(x>>1)!==(u>>1)&&(x>>1)!==(v>>1)).concat([[u^1,v^1]]);
  for(const [red,blue] of [[[[u,v]],B],[B,[[u,v]]]])for(const mark of [0,1]){
   const endpoints=red.flat(),W=endpoints.filter(x=>untouched.includes(x));
   if(W.length!==1||W[0]!==a)continue;
   const deg=[mark,mark];for(const port of endpoints)if(hubs.has(port))deg[hubs.get(port)]++;
   if(deg[0]!==2||deg[1]!==1)continue;
   if(finish(red,mark)&&finish(blue,1-mark))accepted++;
  }
 }
 if(accepted!==(k===3?2:1))throw Error('abstract singleton row: '+[k,accepted]);
 results.push([k,accepted]);
}
return {pairsTested,results};
})());
