function verify() {
  const qsets=[[2],[2,2],[2,2,2],[3,4],[4,5],[2,3,4]];
  function compile(q) {
    const depth=q.length;
    const shifts=(s,token)=>{
      const [stack,selection,mask]=s;
      const level=stack.length;
      const child=token==="(" ? level>0&&level<depth : token==="*"&&level===depth;
      let next=stack;
      if(token==="(" && level<depth && stack!=="done") next=(child?stack.slice(0,-1)+"1":stack)+"0";
      else if(token==="*" && level===depth)next=stack.slice(0,-1)+"1";
      else if(token===")" && stack.endsWith("1"))next=level===1?"done":stack.slice(0,-1);
      else return [];
      if(selection===-1&&token==="(")return [[next,-1,0],[next,level,0]];
      if(selection<0)return [[next,selection,0]];
      const all=(1<<q[selection])-1;
      if(token===")"&&level===selection+1)return mask===all?[[next,-2,0]]:[];
      if(!child||level!==selection+1)return [[next,selection,mask]];
      const free=all^mask, result=[];
      for(let add=free;;add=(add-1)&free){
        result.push([next,selection,mask|add]);
        if(!add)break;
      }
      return result;
    };
    const code={"00":"(","01":")","10":"*"};
    const adjacent=(state,b)=>{
      const [s,p]=state;
      if(s[0]==="pad")return [];
      if(s[0]==="done")return s[1]===-2&&p===""&&b==="0"?[[["pad",-2,0],""]]:[];
      if(p==="")return [[[...s],b]];
      return code[p+b] ? shifts(s,code[p+b]).map(t=>[t,""]) : [];
    };
    const key=s=>JSON.stringify(s);
    const states=[[["",-1,0],""]];
    const ids=new Map([[key(states[0]),0]]);
    const edges=[];
    const ends=[];
    for(let i=0;i<states.length;++i){
      const s=states[i];
      ends.push((s[0][0]==="done"||s[0][0]==="pad")&&s[0][1]===-2&&s[1]==="");
      edges.push(["0","1"].map(b=>adjacent(s,b).map(target=>{
        const k=key(target);
        if(!ids.has(k)){ids.set(k,states.length);states.push(target);}
        return ids.get(k);
      })));
      for(const row of edges[i])if(new Set(row).size!==row.length)throw Error("parallel transition");
    }
    function count(word){
      let counts=new Map([[0,1n]]);
      for(const b of word){
        const next=new Map();
        for(const [s,n] of counts)for(const t of edges[s][Number(b)])next.set(t,(next.get(t)??0n)+n);
        counts=next;
      }
      return [...counts].reduce((sum,[s,n])=>sum+(ends[s]?n:0n),0n);
    }
    return {count,states:states.length};
  }
  const code={"(":"00",")":"01","*":"10"};
  const encode=s=>Array.from(s).map(c=>code[c]).join("");
  const size=t=>t===null?1:2+t.reduce((n,c)=>n+size(c),0);
  const render=t=>t===null?"*":"("+t.map(render).join("")+")";
  const treeCount=(t,q,d=0)=>t===null?0n:
    BigInt(t.length)**BigInt(q[d])+t.reduce((n,c)=>n+treeCount(c,q,d+1),0n);
  let rnd=104729;
  function rand(n){rnd=(1664525*rnd+1013904223)>>>0;return (rnd>>>16)%n;}
  function randomTree(r){return r===0?null:Array.from({length:1+rand(4)},()=>randomTree(r-1));}
  function exactOptimum(q,limit){
    let bound=Array(limit+1).fill(Infinity);bound[1]=0;
    for(let i=q.length-1;i>=0;--i){
      const next=Array(limit+1).fill(Infinity);
      let kchildren=Array(limit+1).fill(Infinity);kchildren[0]=0;
      for(let k=1;k<=limit;++k){
        const costs=Array(limit+1).fill(Infinity);
        for(let m=0;m<=limit;++m)
          for(let d=1;d<=m;++d) if(kchildren[m-d]<Infinity&&bound[d]<Infinity)
            costs[m]=Math.min(costs[m],kchildren[m-d]+bound[d]);
        if(!costs.some(Number.isFinite))break;
        for(let m=0;m+2<=limit;++m)next[m+2]=Math.min(next[m+2],costs[m]+k**q[i]);
        kchildren=costs;
      }
      bound=next;
    }
    return bound;
  }
  function predicted(q){
    let suffix=1;
    const w=q.map(()=>0);
    for(let i=q.length-1;i>=0;--i){w[i]=suffix/q[i];suffix*=1-1/q[i];}
    const alpha=1/(1-suffix);
    const lam=w.map(x=>x*alpha);
    return [alpha,Math.exp(-lam.reduce((s,x)=>s+x*Math.log(x),0))];
  }
  let positive=0,rejected=0,exhaustive=0;
  const summaries=[];
  for(const q of qsets){
    const a=compile(q);
    for(let i=0;i<160;++i){
      const t=randomTree(q.length), rendered=render(t), word=encode(rendered), expected=treeCount(t,q);
      for(const pad of ["","0"]){
        if(a.count(word+pad)!==expected)throw Error("incorrect count");
        ++positive;
      }
      for(const bad of [word+"1","11"+word,word.slice(0,-2)+"10"]){
        if(a.count(bad)!==0n)throw Error("malformed word accepted");
        ++rejected;
      }
      if(word.length!==2*size(t))throw Error("length mismatch");
    }
    // Exhaust all token strings through length eight against a separate recursive parser.
    const parse=(s,i,d)=>{
      if(d===q.length)return s[i]==="*"?[null,i+1]:null;
      if(s[i]!=="(")return null;
      const kids=[];
      ++i;
      while(i<s.length&&s[i]!==")"){
        const child=parse(s,i,d+1);
        if(!child)return null;
        kids.push(child[0]);i=child[1];
      }
      return kids.length&&s[i]===")"?[kids,i+1]:null;
    };
    for(let len=0,lim=1;len<=8;++len,lim*=3)for(let x=0;x<lim;++x){
      let num=x,s="";
      for(let i=0;i<len;++i){s+="()*"[num%3];num=Math.floor(num/3);}
      const p=parse(s,0,0);
      const expected=p&&p[1]===len?treeCount(p[0],q):0n;
      if(a.count(encode(s))!==expected)throw Error("exhaustive mismatch: "+s);
      ++exhaustive;
    }
    const optimum=exactOptimum(q,360);
    const [alpha,C]=predicted(q);
    for(let n=2*q.length+1;n<=360;++n){
      if(!Number.isFinite(optimum[n])||optimum[n]+1e-9<C*(n/(2*q.length+1))**alpha)throw Error("bad optimum");
    }
    summaries.push({q,states:a.states,alpha,C,minAt360:optimum[360],relativeAt360:optimum[360]/(C*360**alpha)});
  }
  return {positive,rejected,exhaustive,summaries};
}

console.log(verify());
