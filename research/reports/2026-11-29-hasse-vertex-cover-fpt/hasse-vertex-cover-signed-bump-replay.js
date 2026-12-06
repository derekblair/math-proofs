"use strict";

function replay() {
  function bits(mask) {
    const ids=[];
    for(let m=mask;m;m&=m-1)ids.push(31-Math.clz32(m&-m));
    return ids;
  }
  function closure(rows) {
    const r=rows.slice();
    for(let k=0;k<r.length;k++){
      for(let i=0;i<r.length;i++)if(r[i]&(1<<k))r[i]|=r[k];
    }
    return r;
  }
  function hasse(P) {
    return P.map(row=>bits(row).reduce((r,v)=>r&~P[v],row));
  }
  function cover(H) {
    const n=H.length,F=1<<n;
    let answer=F-1;
    for(let s=0;s<F;s++){
      if(bits(s).length>=bits(answer).length)continue;
      if(H.every((row,v)=>(s&(1<<v)) || (row&~s)===0))answer=s;
    }
    return bits(answer);
  }
  function count(P) {
    const n=P.length,F=1<<n,dp=Array(F).fill(0n);
    dp[0]=1n;
    for(let s=0;s<F;s++){
      if(dp[s]===0n)continue;
      for(let v=0;v<n;v++){
        if(!(s&(1<<v))&&(P[v]&s)===P[v])dp[s|(1<<v)]+=dp[s];
      }
    }
    return dp[F-1];
  }
  function brute(P,first) {
    const n=P.length,F=(1<<n)-1,total=Array(n+1).fill(0n);
    function visit(mask,last,bumps) {
      if(mask===F){total[bumps]++;return;}
      for(let v=0;v<n;v++){
        if((mask&(1<<v))||(P[v]&mask)!==P[v])continue;
        if(!mask && first!==undefined && v!==first)continue;
        visit(mask|(1<<v),v,bumps+Number(last>=0 && Boolean(P[v]&(1<<last))));
      }
    }
    visit(0,-1,0);
    return total;
  }

  function quotient(H,C,edges,first) {
   const n=H.length;
   const succ=Array(n).fill(-1), pred=Array(n).fill(-1);
   for(const [u,v] of edges){
     if(succ[u]>=0||pred[v]>=0)throw Error("invalid selected degrees");
     succ[u]=v;pred[v]=u;
   }
   if(first!==undefined && pred[first]>=0)return {ways:0n,cycle:false};
   const block=Array(n).fill(-1);
   let blocks=0;
   for(let u=0;u<n;u++)if(pred[u]<0){
     for(let x=u;x>=0;x=succ[x])block[x]=blocks;
     blocks++;
   }
   if(block.some(x=>x<0))throw Error("cycle in chosen cover edges");
   const arcs=Array(blocks).fill(0);
   const circ=new Set(C.map(v=>block[v]));
   for(let v=0;v<n;v++)for(const u of bits(H[v])){
     if(block[u]!==block[v])arcs[block[v]]|=1<<block[u];
   }
   if(first!==undefined){
     const f=block[first];circ.add(f);
     for(let i=0;i<blocks;i++)if(i!==f)arcs[i]|=1<<f;
   }
   if(arcs.some((row,i)=>!circ.has(i)&&bits(row).some(j=>!circ.has(j)))) {
     throw Error("raw contracted edges escaped cover");
   }
   const trans=closure(arcs);
   if(trans.some((r,i)=>r&(1<<i)))return {ways:0n,cycle:true};
   if(hasse(trans).some((row,i)=>!circ.has(i)&&bits(row).some(j=>!circ.has(j)))) {
     throw Error("contracted Hasse edge escaped cover");
   }
   return {ways:count(trans),cycle:false};
  }

  function transfer(P,C,first,config={}) {
    const H=hasse(P),n=P.length, maskC=C.reduce((m,v)=>m|(1<<v),0);
    const types=new Map;
    const pinned=new Set(config.required?.flat()??[]);
    for(let x=0;x<n;x++)if(!(maskC&(1<<x))){
      const out=C.reduce((m,c)=>H[c]&(1<<x)?m|(1<<c):m,0);
      const key=[H[x],out,Number(first===x),pinned.has(x)?x:-1].join(",");
      if(!types.has(key))types.set(key,[]);
      types.get(key).push(x);
    }
    const classes=[...types.values()];
    const used=classes.map(()=>0);
    const slots=C.flatMap(c=>[[c,0],[c,1]]);
    const incoming=Array(n).fill(-1),outgoing=Array(n).fill(-1);
    const constraints=new Set, moments=Array(n+1).fill(0n);
    let orbits=0,cyclic=0;
    function pick(index,mult){
      if(index===slots.length){
        const edges=[];
        for(let u=0;u<n;u++){
          const v=outgoing[u];
          if(v<0)continue;
          if((maskC&(1<<v))&&incoming[v]!==u)return;
          edges.push([u,v]);
        }
        for(const v of C)if(incoming[v]>=0 && outgoing[incoming[v]]!==v)return;
        if(config.required?.some(([u,v])=>outgoing[u]!==v))return;
        if(config.onOrbit){config.onOrbit(edges,classes,used.slice());return;}
        const q=quotient(H,C,edges,first);
        moments[edges.length]+=mult*q.ways;
        orbits++;
        if(q.cycle)cyclic++;
        return;
      }
      const [v,dir]=slots[index];
      const field=dir?outgoing:incoming;
      if(field[v]>=0){pick(index+1,mult);return;}
      constraints.add(v*2+dir);
      pick(index+1,mult);
      constraints.delete(v*2+dir);
      function tryNeighbor(u,ratio=1n){
        const a=dir?v:u,b=dir?u:v;
        if(!(H[b]&(1<<a)) || outgoing[a]>=0 || incoming[b]>=0)return;
        if((maskC&(1<<a))&&constraints.has(a*2+1))return;
        if((maskC&(1<<b))&&constraints.has(b*2))return;
        outgoing[a]=b;incoming[b]=a;
        pick(index+1,mult*ratio);
        outgoing[a]=-1;incoming[b]=-1;
      }
      for(const u of C)tryNeighbor(u);
      for(let t=0;t<classes.length;t++){
        const V=classes[t];
        for(let j=0;j<used[t];j++)tryNeighbor(V[j]);
        if(used[t]<V.length){
          const j=used[t]++;
          tryNeighbor(V[j],BigInt(V.length-j));
          used[t]--;
        }
      }
    }
    pick(0,1n);
    const profile=Array(n+1).fill(0n);
    for(let s=0;s<=n;s++){
      let choose=1n;
      for(let j=0;j<=s;j++){
        profile[j]+=(s-j)%2 ? -moments[s]*choose : moments[s]*choose;
        if(j<s)choose=choose*BigInt(s-j)/BigInt(j+1);
      }
    }
    let exact=0n;
    if(config.required){const l=config.required.length;
      for(let s=l;s<moments.length;s++)exact+=(s-l)%2?-moments[s]:moments[s];
    }
    return {profile,orbits,cyclic,exact};
  }

  function relax(list,i,value,ways){
   const old=list[i];
   if(!old || value>old.value)list[i]={value,ways};
   else if(value===old.value)list[i]={value,ways:old.ways+ways};
  }
  function weighted(P,C,W,first){
   const setC=new Set(C), answer=[null];
   transfer(P,C,first,{onOrbit(edges,classes,used){
     const exact=transfer(P,C,first,{required:edges}).exact;
     if(exact<0n)throw Error("negative exact event");
     if(!exact)return;
     let value=0n,count=exact;
     for(const [u,v] of edges)if(setC.has(u)&&setC.has(v))value+=W[u][v];
     for(let j=0;j<classes.length;j++){
       const V=classes[j],k=used[j],F=1<<k, tokens=V.slice(0,k);
       if(!k)continue;
       const cost=V.map(v=>tokens.map(x=>{
         let sum=0n;
         for(const [u,z] of edges){
           if(u===x)sum+=W[v][z];
           if(z===x)sum+=W[u][v];
         }
         return sum;
       }));
       let dp=Array(F).fill(null);dp[0]={value:0n,ways:1n};
       for(const c of cost){
         const next=Array(F).fill(null);
         for(let f=0;f<F;f++)if(dp[f]){
            const {value,ways}=dp[f];
            relax(next,f,value,ways);
            for(let t=0;t<k;t++)if(!(f&(1<<t)))relax(next,f|(1<<t),value+c[t],ways);
         }
         dp=next;
       }
       value+=dp[F-1].value;count*=dp[F-1].ways;
     }
     relax(answer,0,value,count);
   }});
   return answer[0];
  }
  function addCount(m,z,n){m.set(z,(m.get(z)??0n)+n);}
  function convolve(a,b){
    const m=new Map;
    for(const [x,u] of a)for(const [y,v] of b)addCount(m,x+y,u*v);
    return m;
  }
  function signedSpectrum(P,C,W){
    const setC=new Set(C), hist=new Map;
    transfer(P,C,undefined,{onOrbit(edges,classes,used){
      const exact=transfer(P,C,undefined,{required:edges}).exact;
      if(!exact)return;
      let initial=0n;
      for(const [u,v] of edges)if(setC.has(u)&&setC.has(v))initial+=W[u][v];
      let acc=new Map([[initial,exact]]);
      for(let j=0;j<classes.length;j++){
        const V=classes[j],k=used[j],F=1<<k,tokens=V.slice(0,k);
        if(!k)continue;
        let dp=Array.from({length:F},()=>new Map);
        dp[0].set(0n,1n);
        for(const v of V){
          const next=Array.from({length:F},()=>new Map);
          const cost=tokens.map(x=>edges.reduce((z,[a,b])=>
            z+(a===x?W[v][b]:b===x?W[a][v]:0n),0n));
          for(let f=0;f<F;f++)for(const [s,n] of dp[f]){
            addCount(next[f],s,n);
            for(let t=0;t<k;t++)if(!(f&(1<<t)))
              addCount(next[f|(1<<t)],s+cost[t],n);
          }
          dp=next;
        }
        acc=convolve(acc,dp[F-1]);
      }
      for(const [z,n] of acc)addCount(hist,z,n);
    }});
    return hist;
  }
  function branch(P,C,W,prefix) {
    const live=P.map((_,v)=>v).filter(v=>!prefix.includes(v));
    const Q=live.map(v=>live.reduce((m,u,j)=>m|((P[v]&(1<<u))?1<<j:0),0));
    const D=C.filter(v=>live.includes(v)).map(v=>live.indexOf(v));
    const U=live.map(u=>live.map(v=>W[u][v]));
    const last=prefix.at(-1);
    return live.flatMap((v,j)=>{
      const a=weighted(Q,D,U,j);
      if(!a)return [];
      const cost=last!==undefined && (P[v]&(1<<last))?W[last][v]:0n;
      return [{v,value:a.value+cost,ways:a.ways}];
    });
  }
  function unrankOptimal(P,C,W,r) {
    const prefix=[];
    while(prefix.length<P.length){
      const ls=branch(P,C,W,prefix);
      const max=ls.reduce((x,y)=>x>y.value?x:y.value,ls[0].value);
      let found=false;
      for(const item of ls)if(item.value===max){
        if(r<item.ways){prefix.push(item.v);found=true;break;}
        r-=item.ways;
      }
      if(!found)throw Error("rank out of range");
    }
    return prefix;
  }
  function rankOptimal(P,C,W,word){
    const prefix=[];let rank=0n;
    for(const v of word){
      const ls=branch(P,C,W,prefix);
      const max=ls.reduce((x,y)=>x>y.value?x:y.value,ls[0].value);
      for(const item of ls)if(item.value===max && item.v<v)rank+=item.ways;
      if(!ls.some(item=>item.value===max && item.v===v))throw Error("not optimal");
      prefix.push(v);
    }
    return rank;
  }
  function bruteWeighted(P,W){
    const n=P.length,F=(1<<n)-1,answer=[null],word=[],best=[],hist=new Map;
    function visit(mask,last,total){
      if(mask===F){
        addCount(hist,total,1n);
        if(!answer[0]||total>answer[0].value)best.length=0;
        if(!answer[0]||total>=answer[0].value)best.push(word.slice());
        relax(answer,0,total,1n);return;
      }
      for(let v=0;v<n;v++){
        if((mask&(1<<v))||(P[v]&mask)!==P[v])continue;
        const cost=last>=0 && (P[v]&(1<<last)) ? W[last][v] : 0n;
        word.push(v);visit(mask|(1<<v),v,total+cost);word.pop();
      }
    }
    visit(0,-1,0n);
    return {...answer[0],best,hist};
  }
  let seed=8357;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
  let fixtures=0,rankQueries=0;
  for(let n=1;n<=9;n++)for(let z=0;z<25;z++){
   const p=Array(n).fill(0);
   const centers=[Math.floor(n/3), Math.floor(2*n/3)];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
     if((centers.includes(i)||centers.includes(j))&&random(3)===0)p[j]|=1<<i;
   const P=closure(p),C=cover(hasse(P));
   const W=Array.from({length:n},()=>Array.from({length:n},()=>BigInt(random(19)-9)));
   const a=weighted(P,C,W),b=bruteWeighted(P,W);
   if(a.value!==b.value||a.ways!==b.ways)throw Error("weighted optimum mismatch");
   const hist=signedSpectrum(P,C,W);
   if(hist.size!==b.hist.size||[...hist].some(([z,n])=>b.hist.get(z)!==n))
     throw Error("weighted histogram mismatch");
   if(z<9){
     const ranks=[0,Math.floor(b.best.length/2),b.best.length-1];
     for(const r of new Set(ranks)){
       const l=unrankOptimal(P,C,W,BigInt(r));
       if(l.join()!==b.best[r].join()||rankOptimal(P,C,W,l)!==BigInt(r))
         throw Error("weighted optimal rank mismatch");
       rankQueries++;
     }
   }
   fixtures++;
  }
  return {fixtures,weightedHistograms:fixtures,rankQueries};
}

console.log(replay());
