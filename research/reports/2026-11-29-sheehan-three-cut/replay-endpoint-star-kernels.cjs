"use strict";

function replayEndpointStars() {
  const assert=(ok,data)=>{if(!ok)throw Error(JSON.stringify(data));};
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const key=([u,v])=>Math.min(u,v)*64+Math.max(u,v);
  const has=(e,v)=>e.includes(v);
  const part=(n,es)=>{
    const adj=seq(n).map(()=>[]);
    for(const [u,v] of es){adj[u].push(v);adj[v].push(u);}
    const ids=seq(n).map(()=>-1),groups=[];
    for(const v of seq(n))if(ids[v]<0){
      const queue=[v],id=groups.length;
      ids[v]=id;
      for(const u of queue)for(const w of adj[u])if(ids[w]<0){ids[w]=id;queue.push(w);}
      groups.push(queue);
    }
    return {ids,groups};
  };
  const tree=(n,es)=>es.length===n-1 && part(n,es).groups.length===1;
  function walk(n,es,start,allowed,done){
    const adj=seq(n).map(()=>[]);
    es.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
    function visit(u,seen,edges) {
      if(seen===allowed){done(u,edges);return;}
      for(const [v,i] of adj[u])if((allowed&(1<<v)) && !(seen&(1<<v)))
        visit(v,seen|(1<<v),edges|(1<<i));
    }
    visit(start,1<<start,0);
  }
  function star(n,F1,F2,s,eligible){
    const a=part(n,F1),b=part(n,F2);
    assert(a.groups.length===b.groups.length,[F1,F2,s]);
    const aa=a.ids[s],bb=b.ids[s];
    const candidates=a.groups.map(group=>group.filter(v=>eligible(v)&&b.ids[v]!==bb));
    const used=new Map;
    function augment(i,seen) {
      for(const v of candidates[i]) {
        const j=b.ids[v];
        if(seen.has(j))continue;
        seen.add(j);
        if(!used.has(j)||augment(used.get(j).i,seen)){used.set(j,{v,i});return true;}
      }
      return false;
    }
    for(const i of seq(candidates.length))if(i!==aa&&!augment(i,new Set))return null;
    return [...used.values()].map(({v})=>[s,v]);
  }
  let seed=20261202;
  const rand=m=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%m;
  function perm(n){const a=seq(n);for(let i=n-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
  const cyc=p=>p.map((v,i)=>[v,p[(i+1)%p.length]]);
  let graphs=0,cycles=0,minimalCycles=0,endpointRows=0,badPaths=0,internalRows=0,internalAbsent=0;
  let internalFixture;
  let contractions=0, removedLabels=0, markedKernels=0, kernelGoodChecks=0;
  for(let n=5;n<=12;n++)for(let rep=0;rep<30;rep++){
    const H=cyc(seq(n)),hKeys=new Set(H.map(key));
    let F;
    for(let tr=0;tr<10000;tr++){
      const p=perm(n), cut=n>=6&&rep%3===0?3+rand(n-5):n;
      const f=cut===n?cyc(p):[...cyc(p.slice(0,cut)),...cyc(p.slice(cut))];
      if(f.every(e=>!hKeys.has(key(e)))){F=f;break;}
    }
    assert(F,{n,rep});
    graphs++;
    const all=(1<<n)-1, es=[...H,...F], found=new Set;
    walk(n,es,0,all,(v,m)=>{
      const i=es.findIndex(e=>key(e)===key([0,v]));
      if(i>=0)found.add(m|(1<<i));
    });
    cycles+=found.size;
    if(!found.has(all))throw Error('bad plant');
    const masks=[...new Set([...found].map(x=>x>>>n).filter(x=>x&&x!==all))];
    const minimal=new Set(masks.filter(x=>!masks.some(y=>y!==x&&(x&y)===y)));
    for(const m of found){
      if(!minimal.has(m>>>n))continue;
      const B=F.filter((_,i)=>m&(1<<(n+i))),R=H.filter((_,i)=>!(m&(1<<i)));
      const deg=seq(n).map(v=>B.filter(e=>has(e,v)).length);
      assert(deg.every((d,v)=>d===R.filter(e=>has(e,v)).length),{B,R});
      minimalCycles++;
      for(const s of seq(n))if(deg[s]===1){
        const sw=B.find(e=>has(e,s)),sr=R.find(e=>has(e,s));
        const w=sw.find(v=>v!==s),r=sr.find(v=>v!==s);
        const P=B.filter(e=>e!==sw), Q=R.filter(e=>e!==sr);
        const T=star(n,P,Q,s,v=>deg[v]<=1);
        assert(T&&tree(n,P.concat(T))&&tree(n,Q.concat(T)),{s,B,R,T});
        const C=H.filter(e=>e!==sr).concat(P);
        let good=0,bad=0; const directBad=new Map;
        walk(n,C,s,all,(z,red)=>{
          if(z!==r&&z!==w)return;
          if(tree(n,C.filter((_,i)=>!(red&(1<<i))).concat(T)))good++;
        });
        for(const t of [r,w])walk(n,C,t,all^(1<<s),(z,red)=>{
          const rest=C.filter((_,i)=>!(red&(1<<i)));
          for(const e of T)if(has(e,z)&&tree(n,rest.concat(T.filter(f=>f!==e)))){bad++;const k=t*n+z;directBad.set(k,(directBad.get(k)??0)+1);}
        });
        assert(good===2 && bad%2===0,{n,s,B,R,T,good,bad});
        const active=seq(n).reduce((m,v)=>deg[v]?m|(1<<v):m,0);
        const eligibleTerminal=v=>deg[v]||deg[(v+n-1)%n]||deg[(v+1)%n];
        // Keep only the active roster, and the specified terminal if inactive.
        // A red surrogate whose expanded arc has a suppressed vertex is mandatory.
        const conditioned=(t,z,goodBranch)=>{
          const km=goodBranch?active:active|(1<<z);
          const kept=seq(n).filter(v=>km&(1<<v));
          const id=new Map(kept.map((v,i)=>[v,i])), m=kept.length;
          const project=e=>e.map(v=>id.get(v));
          const cp=[];let mandatory=0;
          for(const [u,v] of cyc(kept)){
            if(key([u,v])===key(sr)&&((u+1)%n===v))continue;
            if((u+1)%n!==v)mandatory|=1<<cp.length;
            cp.push(project([u,v]));
          }
          cp.push(...P.map(project));
          const tt=T.filter(e=>e.every(v=>id.has(v))).map(project);
          let count=0;
          walk(m,cp,id.get(t),((1<<m)-1)^(goodBranch?0:1<<id.get(s)),(end,mask)=>{
            if((mask&mandatory)!==mandatory)return;
            const rest=cp.filter((_,i)=>!(mask&(1<<i)));
            if(goodBranch) {
              if((end===id.get(r)||end===id.get(w))&&tree(m,rest.concat(tt)))count++;
            } else if(end===id.get(z)) {
              for(const e of tt)if(has(e,end)&&tree(m,rest.concat(tt.filter(f=>f!==e))))count++;
            }
          });
          return count;
        };
        const kernelGood=conditioned(s,s,true);
        kernelGoodChecks++;
        let kernelBad=0;
        for(const t of [r,w])for(const z of seq(n))if(z!==s&&z!==t&&eligibleTerminal(z)){
          const x=conditioned(t,z,false);assert(x===(directBad.get(t*n+z)??0),{n,t,z,x,orig:directBad.get(t*n+z)});kernelBad+=x;
          markedKernels++;
        }
        assert(kernelGood===good&&kernelBad===bad,{n,s,B,R,kernelGood,kernelBad,good,bad});
        const compressedMask=seq(n).reduce((mask,v)=> {
          const discard=deg[v]===0 && deg[(v+n-1)%n]===0 && deg[(v+1)%n]===0;
          return discard?mask:mask|(1<<v);
        },0);
        if(compressedMask!==all){
          const kept=seq(n).filter(v=>compressedMask&(1<<v));
          const id=new Map(kept.map((v,i)=>[v,i]));
          const project=e=>e.map(v=>id.get(v));
          const hp=cyc(kept).filter(e=>key(e)!==key(sr)), n2=kept.length;
          const cc=hp.concat(P).map(project);
          const tt=T.filter(e=>e.every(v=>id.has(v))).map(project);
          const roster=(1<<n2)-1,s2=id.get(s),r2=id.get(r),w2=id.get(w);
          let compressedGood=0,compressedBad=0;
          walk(n2,cc,s2,roster,(z,red)=>{
            if(z!==r2&&z!==w2)return;
            if(tree(n2,cc.filter((_,i)=>!(red&(1<<i))).concat(tt)))compressedGood++;
          });
          for(const t of [r2,w2])walk(n2,cc,t,roster^(1<<s2),(z,red)=>{
            const rest=cc.filter((_,i)=>!(red&(1<<i)));
            for(const e of tt)if(has(e,z)&&tree(n2,rest.concat(tt.filter(f=>f!==e))))compressedBad++;
          });
          assert(compressedGood===good&&compressedBad===bad,{B,R,s,compressedGood,compressedBad,good,bad});
          contractions++;removedLabels+=n-kept.length;
        }
        endpointRows++;badPaths+=bad;
      }else if(deg[s]===2){
        const boot=B.filter(e=>has(e,s));
        const sr=R.find(e=>has(e,s));
        for(const sw of boot){
          internalRows++;
          const P=B.filter(e=>e!==sw),Q=R.filter(e=>e!==sr);
          const T=star(n,P,Q,s,()=>true);
          if(!T){
            internalAbsent++;
            if(!internalFixture)internalFixture={n,H,F,B,R,s,sw,sr};
          }
        }
      }
    }
  }
  return {graphs,cycles,minimalCycles,endpointRows,badPaths,internalRows,internalAbsent,internalFixture,contractions,removedLabels,markedKernels,kernelGoodChecks};
}
console.log(JSON.stringify(replayEndpointStars(), null, 2));
