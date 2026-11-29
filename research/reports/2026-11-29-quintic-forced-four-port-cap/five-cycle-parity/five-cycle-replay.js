function replay() {
  const range=n=>Array.from({length:n},(_,i)=>i);
  const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
  const perm=a=>a.length?a.flatMap((x,i)=>perm([...a.slice(0,i),...a.slice(i+1)]).map(xs=>[x,...xs])):[[]];
  const orders=perm([1,2,3,4]).filter(a=>a[0]<a[3]).map(a=>[0,...a]);
  const low=bits=>bits&-bits, idx=bit=>31-Math.clz32(bit);
  const pairKey=(a,b)=>Math.min(a,b)*5+Math.max(a,b);
  function matching(a,b,c,d) {
    const x=pairKey(a,b),y=pairKey(c,d);
    return 25*Math.min(x,y)+Math.max(x,y);
  }
  function addEdge(graph,a,b) {graph[a]|=1<<b;graph[b]|=1<<a;}
  function parity(bits) {
    let p=0;
    while(bits){bits^=low(bits);p^=1;}
    return p;
  }
  function graph(n,free,bits){
    const adj=Array(n).fill(0);
    free.forEach(([a,b],i)=>{if((bits>>i)&1)addEdge(adj,a,b);});
    for(let a=0;a<n-1;++a) if(parity(adj[a])!==Number(a>=5))addEdge(adj,a,n-1);
    if(parity(adj[n-1])!==Number(n-1>=5))throw Error("wrong last degree");
    return adj;
  }
  function counts(adj){
    const n=adj.length, full=(1<<n)-1, memo=new Int32Array((full+1)*n*n).fill(-1);
    function paths(mask,a,b){
      if(a===b)return +(mask===(1<<a));
      const key=(mask*n+a)*n+b;
      if(memo[key]>=0)return memo[key];
      const rest=mask^(1<<a);
      let total=0;
      for(let next=adj[a]&rest;next;next^=low(next)) total+=paths(rest,idx(low(next)),b);
      return memo[key]=total;
    }
    const two=Array(25).fill(0);
    pairs(range(5)).forEach(([a,b])=>two[pairKey(a,b)]=paths(full,a,b));
    const four=range(5).map(omitted=>{
      const [a,b,c,d]=range(5).filter(x=>x!==omitted);
      return [[a,b,c,d],[a,c,b,d],[a,d,b,c]].map(([u,v,w,x])=>{
        const init=(1<<u)|(1<<v), free=full^init^(1<<w)^(1<<x);
        let count=0;
        for(let s=free;;s=(s-1)&free){
          const block=init|s;
          count+=paths(block,u,v)*paths(full^block,w,x);
          if(!s)break;
        }
        return [matching(u,v,w,x),count];
      });
    });
    return {two,four};
  }
  function literalCount(cap,order){
    const k=cap.length, adj=[...cap,0,0,0,0,0], n=adj.length;
    for(let i=0;i<5;++i){
      addEdge(adj,i,k+i);
      addEdge(adj,k+order[i],k+order[(i+1)%5]);
    }
    const memo=new Map();
    function walk(last,pending){
      if(!pending)return adj[last]&1;
      const key=pending*n+last;
      if(memo.has(key))return memo.get(key);
      let total=0;
      for(let pos=adj[last]&pending;pos;pos^=low(pos))total+=walk(idx(low(pos)),pending^low(pos));
      memo.set(key,total);
      return total;
    }
    return walk(0,((1<<n)-1)^1)/2;
  }
  let seed=20261129;
  function random(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  let graphs=0,tests=0,positive=0,literal=0,pure=0,oddPure=0;
  for(const n of [5,7,9]){
    const free=pairs(range(n-1));
    const bound=1<<free.length;
    const cases=n<=7?bound:2500;
    for(let j=0;j<cases;++j){
      const cap=graph(n,free,n<=7?j:random()%bound);
      const {two,four}=counts(cap);
      const nonzero=four.flat().filter(([,x])=>x>0);
      if(!two.some(Boolean)&&nonzero.length){
        ++pure;
        if(nonzero.some(([,x])=>x%2))++oddPure;
      }
      for(const order of orders){
        let total=0;
        order.forEach((center,i)=>{
          const left=order[(i+4)%5],right=order[(i+1)%5];
          const key=matching(left,right,order[(i+2)%5],order[(i+3)%5]);
          const compatible=four[center].reduce((sum,[m,count])=>sum+(m===key?0:count),0);
          const rightPaths=two[pairKey(center,right)];
          const incident=two[pairKey(center,left)]+rightPaths;
          if(compatible%2!==incident%2)throw Error("parity counterexample");
          if(compatible)++positive;
          ++tests;
          total+=compatible+rightPaths;
        });
        if(j<15){
          if(total!==literalCount(cap,order))throw Error("failed literal replay");
          ++literal;
        }
      }
      ++graphs;
    }
  }
  return {graphs,testerOrders:tests/5,parityIdentities:tests,positive,literal,pure,oddPure};
}

console.log(replay());
