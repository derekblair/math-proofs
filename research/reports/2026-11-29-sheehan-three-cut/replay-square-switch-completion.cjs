"use strict";

function verifyAlternatingRepair() {
  const seq = n => Array.from({length:n}, (_,i)=>i);
  const cyc = p => p.map((v,i)=>[v,p[(i+1)%p.length]]);
  const key = ([a,b]) => Math.min(a,b)*64+Math.max(a,b);
  function check(ok, context) { if (!ok) throw Error(JSON.stringify(context)); }
  let state=20261202;
  const rnd=n=>((state=(Math.imul(1664525,state)+1013904223)>>>0)>>>8)%n;
  function perm(n) {
    const p=seq(n);
    for(let i=n-1;i>0;i--){const j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]];}
    return p;
  }
  function component(n,es) {
    const parent=seq(n);
    const find=v=>parent[v]===v?v:parent[v]=find(parent[v]);
    for(const [a,b] of es)parent[find(a)]=find(b);
    const ids=parent.map((_,v)=>find(v));
    return {ids,count:new Set(ids).size};
  }
  function factors(n,es) {
    const suffix=Array.from({length:es.length+1},()=>seq(n).map(()=>0));
    for(let i=es.length-1;i>=0;i--){
      suffix[i]=suffix[i+1].slice();
      for(const v of es[i])suffix[i][v]++;
    }
    const out=[],deg=seq(n).map(()=>0);
    function visit(i,m) {
      if(deg.some((d,v)=>d>2||d+suffix[i][v]<2))return;
      if(i===es.length){out.push(m);return;}
      visit(i+1,m);
      for(const u of es[i])deg[u]++;
      visit(i+1,m|(1<<i));
      for(const u of es[i])deg[u]--;
    }
    visit(0,0);return out;
  }
  function circuits(n,H,F,m,pairing) {
    const f=H.concat(F),N=H.length;
    const changed=f.flatMap((e,i)=>i<N?(!(m&(1<<i))?[i]:[]):(m&(1<<i)?[i]:[]));
    const at=seq(n).map(v=>changed.filter(i=>f[i].includes(v)));
    const adj=new Map(changed.map(i=>[i,[]]));
    for(let v=0;v<n;v++){
      const a=at[v].filter(i=>i<N), b=at[v].filter(i=>i>=N);
      check(a.length===b.length,{m,v});
      if(a.length===2 && (pairing&(1<<v)))b.reverse();
      a.forEach((e,i)=>{adj.get(e).push(b[i]);adj.get(b[i]).push(e);});
    }
    const seen=new Set,out=[];
    for(const i of changed)if(!seen.has(i)){
      const group=[i];seen.add(i);
      for(const e of group)for(const j of adj.get(e))if(!seen.has(j)){seen.add(j);group.push(j);}
      const red=group.filter(e=>e<N),blue=group.filter(e=>e>=N);
      check(red.length>=2&&red.length===blue.length,{m,red,blue});
      out.push({red,blue,mask:group.reduce((x,j)=>x|(1<<j),0)});
    }
    return out;
  }
  let graphs=0,totalFactors=0,trials=0,subsets=0,mixed=0,repairs=0;
  let pure=0,pureRepairs=0,minimal=0,sharp,minComponentsChecks=0,weightedChecks=0,longSubsetChecks=0;
  for(let n=6;n<=11;n++)for(let it=0;it<22;it++){
    const H=cyc(seq(n)), rim=new Set(H.map(key)), planted=(1<<n)-1;
    let F;
    for(let a=0;a<10000;a++){
      const p=perm(n),cut=it%3===0?3+rnd(n-5):n;
      const tmp=cut===n?cyc(p):[...cyc(p.slice(0,cut)),...cyc(p.slice(cut))];
      if(tmp.every(e=>!rim.has(key(e)))){F=tmp;break;}
    }
    check(F,{n,it});
    const edges=H.concat(F),facts=factors(n,edges);
    const part=new Map(facts.map(m=>[m,component(n,edges.filter((_,i)=>m&(1<<i)))]));
    const blueSupports=facts.filter(m=>part.get(m).count===1&&m!==planted).map(m=>m>>>n);
    const minBlue=new Set(blueSupports.filter(b=>!blueSupports.some(a=>a!==b&&(a&b)===a)));
    graphs++;totalFactors+=facts.length;
    for(const m of facts)if(m!==planted)for(const p of [0,(1<<n)-1,rnd(1<<n)]){
      trials++;
      const moves=circuits(n,H,F,m,p);
      check(moves.reduce((acc,x)=>acc^x.mask,planted)===m,{m,p});
      const squares=moves.filter(o=>o.red.length===2),long=moves.filter(o=>o.red.length!==2);
      const root=long.reduce((acc,x)=>acc^x.mask,planted);
      const start=part.get(root);
      check(start,{m,p,root});
      let best=Infinity;
      const weights=squares.map(x=>1+((x.mask>>>1)%17));
      // Cross-check the minimum component count and weighted Hamilton completion
      // at every choice of the longer circuits, not only the full long set.
      for(let ls=0;ls<(1<<long.length);ls++){
        let q=planted;
        long.forEach((x,i)=>{if(ls&(1<<i))q^=x.mask});
        const P=part.get(q);check(P,{q,ls});
        let literal=P.count,money=Infinity;
        for(let ss=0;ss<(1<<squares.length);ss++){
          let f=q,cost=0;
          squares.forEach((x,i)=>{if(ss&(1<<i)){f^=x.mask;cost+=weights[i]}});
          const c=part.get(f).count;literal=Math.min(literal,c);
          if(c===1&&(ls||ss))money=Math.min(money,cost);
        }
        const kinds=[...new Set(P.ids)], rev=new Map(kinds.map((x,i)=>[x,i]));
        const edgesQ=squares.map(x=>x.red.map(i=>rev.get(P.ids[H[i][0]])));
        const fromQ=component(kinds.length,edgesQ);
        check(literal===fromQ.count,{q,ls,literal,predicted:fromQ.count});minComponentsChecks++;
        let mw=Infinity;
        if(ls){
          const picked=[];let weight=0;
          for(const i of seq(squares.length).sort((a,b)=>weights[a]-weights[b])){
            const [a,b]=edgesQ[i],p=component(kinds.length,picked);
            if(p.ids[a]!==p.ids[b]){picked.push([a,b]);weight+=weights[i]}
          }
          if(picked.length===kinds.length-1)mw=weight;
        } else {
          // Close chords in rim order. Only later-opening chords still open cross.
          const startAt=new Map(),endAt=new Map();
          squares.forEach((x,i)=>{
            const [a,b]=x.red.slice().sort((u,v)=>u-v);
            const identifies=part.get(planted^x.mask).count===1;
            if(identifies){mw=Math.min(mw,weights[i]);return;}
            startAt.set(a,i);endAt.set(b,i);
          });
          const open=new Map;
          for(let j=0;j<n;j++){
            if(startAt.has(j))open.set(startAt.get(j),j);
            if(endAt.has(j)){
              const i=endAt.get(j),a=open.get(i);open.delete(i);
              for(const [v,b] of open)if(b>a)mw=Math.min(mw,weights[i]+weights[v]);
            }
          }
        }
        check(money===mw,{q,ls,money,mw});weightedChecks++;longSubsetChecks++;
      }
      for(let selection=0;selection<(1<<squares.length);selection++){
        if(!selection&&!long.length)continue;
        let y=root,used=0;
        squares.forEach((x,i)=>{if(selection&(1<<i)){y^=x.mask;used++;}});
        check(part.has(y),{m,p,y});
        if(part.get(y).count===1)best=Math.min(best,used);
        subsets++;
      }
      if(!long.length){
        const one=squares.some(x=>part.get(planted^x.mask).count===1);
        let pair=false;
        for(const [i,x] of squares.entries())for(const y of squares.slice(i+1)){
          const [a,b]=x.red.slice().sort((u,v)=>u-v), [c,d]=y.red;
          if((a<c&&c<b)!==(a<d&&d<b))pair=true;
        }
        const predicted=one?1:pair?2:Infinity;
        check(best===predicted,{m,p,best,predicted});
        pure++;
        if(best<Infinity)pureRepairs++;
      }else{
        const vertices=[...new Set(start.ids)];
        const treeEdges=[];
        const lookup=new Map(vertices.map((v,i)=>[v,i]));
        let chosen=root;
        for(const x of squares){
          const ids=x.red.map(i=>lookup.get(start.ids[H[i][0]]));
          const c=component(vertices.length,treeEdges);
          if(c.ids[ids[0]]===c.ids[ids[1]])continue;
          treeEdges.push(ids);chosen^=x.mask;
        }
        const predicted=treeEdges.length===vertices.length-1?vertices.length-1:Infinity;
        check(best===predicted,{m,p,best,predicted});
        if(predicted<Infinity){
          check(part.get(chosen).count===1,{m,p,chosen});
          repairs++;
        }
        mixed++;
        if(part.get(m).count===1&&minBlue.has(m>>>n)){
          check(squares.length===vertices.length-1,{m,p});
          minimal++;
          if(squares.length&&(!sharp||squares.length>sharp.s))sharp={
            n,H,F,B:F.filter((_,i)=>m&(1<<(n+i))),R:H.filter((_,i)=>!(m&(1<<i))),
            p,s:squares.length,cycles:vertices.length, groups:moves.map(x=>({R:x.red.map(i=>edges[i]),B:x.blue.map(i=>edges[i])}))
          };
        }
      }
    }
  }
  return {graphs,totalFactors,trials,subsets,mixed,repairs,pure,pureRepairs,minimal,minComponentsChecks,weightedChecks,longSubsetChecks,sharp};
}
console.log(JSON.stringify(verifyAlternatingRepair(), null, 2));
