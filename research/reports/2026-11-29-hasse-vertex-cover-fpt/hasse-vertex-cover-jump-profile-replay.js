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
  function brute(P,first,order) {
    const n=P.length,F=(1<<n)-1,total=Array(n+1).fill(0n);
    function visit(mask,last,bumps) {
      if(mask===F){total[bumps]++;return;}
      for(let v=0;v<n;v++){
        if((mask&(1<<v))||(P[v]&mask)!==P[v])continue;
        if(!mask && first!==undefined && v!==first)continue;
        if(order && v===order[1] && !(mask&(1<<order[0])))continue;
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

  function transfer(P,C,first,scored=hasse(P),pin=[]) {
    const H=hasse(P),n=P.length, maskC=C.reduce((m,v)=>m|(1<<v),0);
    const types=new Map;
    for(let x=0;x<n;x++)if(!(maskC&(1<<x))){
      const out=C.reduce((m,c)=>H[c]&(1<<x)?m|(1<<c):m,0);
      const key=[H[x],out,Number(first===x),pin.includes(x)?x:-1].join(",");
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
        if(!(H[b]&scored[b]&(1<<a)) || outgoing[a]>=0 || incoming[b]>=0)return;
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
    return {profile,orbits,cyclic};
  }
  let seed=81031;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
  let fixtures=0,firstQueries=0,orbits=0,cycles=0,genuineHasse=0,pairQueries=0;
  function exercise(raw,doFirst=false){
   const P=closure(raw), C=cover(hasse(P));
   if(C.length<cover(P).length)genuineHasse++;
   function check(f){
     const a=transfer(P,C,f),b=brute(P,f);
     if(a.profile.some((x,i)=>x!==b[i]))throw Error("wrong profile");
     orbits+=a.orbits;cycles+=a.cyclic;
   }
   check();fixtures++;
   if(doFirst)for(let f=0;f<P.length;f++){check(f);firstQueries++;}
   if(doFirst){
     const H=hasse(P);
     for(let x=0;x<P.length;x++)for(let y=0;y<P.length;y++){
       if(x===y || (P[x]&(1<<y)) || (P[y]&(1<<x)))continue;
       const raw=P.slice();raw[y]|=1<<x;
       const Q=closure(raw),D=[...new Set([...C,x])];
       if(hasse(Q).some((r,v)=>(r&~H[v]&~(v===y?1<<x:0))!==0))
         throw Error("spurious new cover");
       const a=transfer(Q,D,undefined,H,[x,y]),b=brute(P,undefined,[x,y]);
       if(a.profile.some((u,i)=>u!==b[i]))throw Error("wrong pairwise profile");
       pairQueries++;
     }
   }
  }
  for(let n=0;n<=5;n++){
   const e=[];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);
   for(let s=0;s<(1<<e.length);s++){
     const r=Array(n).fill(0);
     e.forEach(([u,v],i)=>{if(s&(1<<i))r[v]|=1<<u;});
     exercise(r,(s%13)===0);
   }
  }
  for(let n=6;n<=9;n++)for(let z=0;z<50;z++){
   const r=Array(n).fill(0);
   const centers=[1,n-2];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
     if((centers.includes(i)||centers.includes(j))&&random(3)===0)r[j]|=1<<i;
   }
   exercise(r,z%3===0);
  }
  exercise([0,0,3,3],true);
  return {fixtures,firstQueries,orbits,cycles,genuineHasse,pairQueries};
}

console.log(replay());
