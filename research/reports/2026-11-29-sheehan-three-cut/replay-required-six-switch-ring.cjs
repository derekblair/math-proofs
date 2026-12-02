"use strict";

function verifyLongSwitchRing(){
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const key=([a,b])=>a<b?`${a},${b}`:`${b},${a}`;
  const assert=(condition,data)=>{if(!condition)throw Error(JSON.stringify(data));};
  const comp=(n,edges)=>{
    const adj=seq(n).map(()=>[]);
    for(const [u,v] of edges){adj[u].push(v);adj[v].push(u);}
    const seen=new Set;
    let count=0;const sizes=[];
    for(const i of seq(n))if(!seen.has(i)){
      count++;
      const q=[i];seen.add(i);
      for(const u of q)for(const v of adj[u])if(!seen.has(v)){seen.add(v);q.push(v);}
      sizes.push(q.length);
    }
    return {count,adj,sizes};
  };
  let graphs=0,subsets=0,proper=0,positive=0,bipartite=0;
  let sample;
  for(let m=3;m<=14;m++){
    const q=3*m,n=3*q;
    const a=j=>3*j, b=j=>3*j+1, z=j=>3*j+2;
    const label=seq(m).flatMap(i=>[(i+m-1)%m,i,(i+1)%m]);
    const predecessor=label.map((g,i)=>{
      let p=(i+q-1)%q;
      while(label[p]!==g)p=(p+q-1)%q;
      return p;
    });
    const red=seq(n).map(v=>[v,(v+1)%n]);
    const B=seq(q).map(j=>[a(j),b(predecessor[j])]);
    const F=B.concat(seq(q).map(j=>[a(j),b((j+2)%q)]),seq(q).map(j=>[z(j),z((j+1)%q)]));
    const E=red.concat(F);
    assert(E.length===new Set(E.map(key)).size&&E.every(([u,v])=>u!==v),{m,E});
    assert(comp(n,E).adj.every(x=>x.length===4),{m});
    if(!(m&1)){
      assert(E.every(([u,v])=>(u+v)%2===1),{m});
      bipartite++;
    }
    const cubicMatching=seq(q).map(j=>[2*j+1,2*((j+1)%q)]);
    const cubicRed=seq(q).map(j=>[2*j,2*j+1]);
    const cubicBlue=seq(q).map(j=>[2*j,2*predecessor[j]+1]);
    const cubic=cubicMatching.concat(cubicRed,cubicBlue);
    assert(new Set(cubic.map(key)).size===3*q&&cubic.every(([u,v])=>(u+v)%2===1)&&comp(2*q,cubic).adj.every(l=>l.length===3),{m,cubic});
    graphs++;
    for(let s=0;s<(1<<m);s++){
      const use=g=>Boolean(s&(1<<g));
      const factor=red.filter(([u])=>u%3!==0||!use(label[u/3]))
        .concat(B.filter((_,j)=>use(label[j])));
      const {count,adj,sizes}=comp(n,factor);
      assert(adj.every(x=>x.length===2),{m,s});
      const runs=seq(m).filter(i=>use(i)&&!use((i+m-1)%m)).length;
      assert(count===2*runs+1,{m,s,count,runs});
      assert(sizes.filter(u=>u===6).length===2*runs&&sizes.includes(n-12*runs),{m,s,sizes});
      const short=cubicMatching.concat(cubicRed.filter((_,j)=>!use(label[j])),cubicBlue.filter((_,j)=>use(label[j])));
      const small=comp(2*q,short);
      assert(small.count===count&&small.sizes.filter(u=>u===4).length===2*runs&&small.sizes.includes(2*q-8*runs),{m,s,small});
      if(s&&s!==(1<<m)-1){proper++;assert(count>=3,{m,s});}
      if(count===1)positive++;
      subsets++;
    }
    const blueComponents=comp(n,F).count;
    assert(blueComponents===(m%2?2:3),{m,blueComponents});
    if(m===4)sample={m,vertices:n,blueComponents};
  }
  // Separately verify on m=3,4 that every balanced subset of the supplied blue
  // edges is a union of full triples, by exhaustively testing its degrees.
  let rawSupports=0,balancedSupports=0;
  for(const m of [3,4]){
    const q=3*m;
    const word=seq(m).flatMap(i=>[(i+m-1)%m,i,(i+1)%m]);
    const pred=word.map((g,i)=>{let p=(i+q-1)%q;while(word[p]!==g)p=(p+q-1)%q;return p;});
    for(let support=0;support<(1<<q);support++){
      rawSupports++;
      let to=0;
      for(let j=0;j<q;j++)if(support&(1<<j))to|=1<<pred[j];
      const whole=seq(m).every(g=>{
        const k=seq(q).filter(j=>word[j]===g&&Boolean(support&(1<<j))).length;
        return k===0||k===3;
      });
      assert((support===to)===whole,{m,support});
      if(whole)balancedSupports++;
    }
  }
  return {graphs,subsets,proper,positive,bipartite,rawSupports,balancedSupports,sample};
}
console.log(JSON.stringify(verifyLongSwitchRing(), null, 2));
