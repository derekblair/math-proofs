function replay(){
  function compile(t){
    const initial=[0,0,0],final=[3,0,0];
    const states=[initial],id=new Map([[initial.join(","),0]]),edges=[];
    for(let i=0;i<states.length;++i){
      const [mode,rank,phase]=states[i];
      edges.push([0,1].map(bit=>{
        let next;
        if(mode===3)next=[final];
        else if(bit===1&&phase+1<t-1)next=[[mode,rank,phase+1]];
        else{
          const token=bit===0?phase:t-1;
          if(mode===0)next=[initial,[1,token,0]];
          else if(mode===1)next=[token>rank?[2,token,0]:[1,rank,0],final];
          else next=token>=rank?[[2,Math.max(rank,token),0],final]:[[2,rank,0]];
        }
        return next.map(s=>{
          const k=s.join(",");
          if(!id.has(k)){id.set(k,states.length);states.push(s);}
          return id.get(k);
        });
      }));
      if(edges[i].some(row=>new Set(row).size!==row.length))throw Error("parallel edge");
    }
    function count(word){
      let row=Array(states.length).fill(0);row[0]=1;
      for(const b of word){
        const next=Array(states.length).fill(0);
        row.forEach((v,i)=>{if(v)for(const j of edges[i][Number(b)])next[j]+=v;});
        row=next;
      }
      return row[id.get(final.join(","))];
    }
    return {count,stateCount:states.length};
  }
  function tokenize(word,t){
    let run=0;
    const tokens=[];
    for(const b of word){
      if(b==="0"){tokens.push(run);run=0;}
      else {++run;if(run===t-1){tokens.push(t-1);run=0;}}
    }
    return tokens;
  }
  function pairs(tokens){
    let total=0;
    for(let i=0;i<tokens.length;++i){
      let between=-1;
      for(let j=i+1;j<tokens.length;++j){
        if(Math.max(tokens[i],tokens[j])>=between)++total;
        between=Math.max(between,tokens[j]);
      }
    }
    return total;
  }
  function recursion(tokens,t){
    if(t===1)return tokens.length*(tokens.length-1)/2;
    const blocks=[[]];
    for(const x of tokens)if(x===t-1)blocks.push([]);else blocks[blocks.length-1].push(x);
    const k=blocks.length-1;
    return k*(tokens.length-k)+k*(k-1)/2+blocks.reduce((s,b)=>s+recursion(b,t-1),0);
  }
  function exactDP(t,limit) {
    const min=[Array.from({length:limit+1},(_,n)=>n*(n-1)/2)];
    for(let level=1;level<t;++level) {
      const old=min[level-1],newMin=Array(limit+1).fill(Infinity);
      let blocks=old;
      for(let k=0;k<=limit;++k){
        for(let n=k;n<=limit;++n)newMin[n]=Math.min(newMin[n],k*(n-k)+k*(k-1)/2+blocks[n-k]);
        const next=Array(limit+1).fill(Infinity);
        for(let n=0;n+k<limit;++n)
          for(let x=0;x<=n;++x)next[n]=Math.min(next[n],blocks[n-x]+old[x]);
        blocks=next;
      }
      min.push(newMin);
    }
    return min;
  }
  let words=0, tokenWords=0;
  const machine=[];
  const minima=exactDP(6,240);
  for(let t=2;t<=6;++t){
    const nfa=compile(t);
    const limit=14;
    let maxZero=0;
    for(let n=0;n<=limit;++n){
      for(let mask=0;mask<1<<n;++mask){
        const word=n?mask.toString(2).padStart(n,"0"):"";
        const tok=tokenize(word,t);
        const count=nfa.count(word),score=pairs(tok);
        if(count!==score||score!==recursion(tok,t))throw Error("literal count disagrees");
        if(count<0||count>n*(n-1)/2||Boolean(count)!==(tok.length>=2))throw Error("support bound");
        if(count===0)maxZero=Math.max(maxZero,n);
        ++words;
      }
    }
    if(maxZero!==2*t-3||nfa.count("1".repeat(2*t-3)))throw Error("threshold mismatch");
    for(let n=0;n<=6;++n){
      let best=Infinity;
      const total=t**n;
      for(let k=0;k<total;++k){
        const digits=[];let u=k;
        for(let j=0;j<n;++j){digits.push(u%t);u=Math.floor(u/t);}
        best=Math.min(best,pairs(digits));
        ++tokenWords;
      }
      if(best!==minima[t-1][n])throw Error("integer recurrence disagreement");
    }
    const lead=t*Math.pow(.5,1/t),n=240;
    machine.push({t,stateCount:nfa.stateCount,largestRejected:maxZero,
      alpha:1+1/t,lead,minAt240:minima[t-1][n],ratioAt240:minima[t-1][n]/(lead*n**(1+1/t))});
  }
  return {words,tokenWords,machine};
}

console.log(replay());
