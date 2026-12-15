const {optimizer}=require("./solver");
function bruteURM(n,E){
 let opt=0;const A=Array.from({length:n},()=>[]);
 for(const [u,v] of E){A[u].push(v);A[v].push(u);}
 const memo=new Map([[0,1]]);
 function perfect(S){
  if(memo.has(S))return memo.get(S);
  const u=31-Math.clz32(S&-S);let c=0;
  for(let v of A[u])if(S>>v&1){c+=perfect(S^1<<u^1<<v);if(c>1){c=2;break;}}
  memo.set(S,c);return c;
 }
 for(let S=0;S<1<<n;S++){
  let w=0;for(let p=S;p;p&=p-1)w++;
  if(w%2===0&&w>2*opt&&perfect(S)===1)opt=w/2;
 }
 return opt;
}

function check(n,E,W,val){
 const A=Array.from({length:n},()=>[]),sat=new Set;
 for(const e of W)for(const u of E[e]){if(sat.has(u))throw Error('repeat endpoint');sat.add(u);}
 if(W.length!==val)throw Error('witness value');
 for(const [u,v] of E)if(sat.has(u)&&sat.has(v)){A[u].push(v);A[v].push(u);}
 function count(S){
   if(!S.size)return 1;
   let u=S.values().next().value,c=0;
   for(const v of A[u])if(S.has(v)){let R=new Set(S);R.delete(u);R.delete(v);c+=count(R);if(c>1)return c;}
   return c;
 }
 if(count(sat)!==1)throw Error('not unique');
}
  function nice(bags,tree,E,r,reverse){
    const adj=bags.map(()=>[]),own=bags.map(()=>[]);
    for(const [a,b] of tree){adj[a].push(b);adj[b].push(a);}
    E.forEach(([u,v],i)=>{
      const a=(reverse?bags.findLastIndex.bind(bags):bags.findIndex.bind(bags))(B=>B.includes(u)&&B.includes(v));if(a<0)throw Error('missing edge bag');own[a].push(i);
    });
    function coercion(T,B){
      for(let v of T.B)if(!B.includes(v))T={k:"fv",B:T.B.filter(w=>w!==v),a:T};
      for(let v of B)if(!T.B.includes(v))T={k:"iv",B:[...T.B,v].sort((a,b)=>a-b),a:T};
      return T;
    }
    function go(u,p){
      let R=null;
      for(let v of adj[u])if(v!==p){
        const C=coercion(go(v,u),bags[u]);
        R=R?{k:"j",B:bags[u],a:R,b:C}:C;
      }
      if(!R)R=coercion({k:"leaf",B:[]},bags[u]);
      for(let i of own[u])R={k:"e",B:bags[u],a:R,e:i};
      return R;
    }
    return coercion(go(r,-1),[]);
  }
const bags=[[0,1,2],[0,1,3],[0,1,4],[0,1,5]];
const tree=[[0,1],[0,2],[0,3]];
const P=[[0,1],...[2,3,4,5].flatMap(j=>[[0,j],[1,j]])];
let tests=0,joins=0;
for(let m=0;m<1<<P.length;m++){
  const E=P.filter((_,i)=>(m>>i&1)!==0);
  const b=bruteURM(6,E);
  // Choose core and leaf roots; induce different join arrangements and
  // process the common edge 0--1 before/after different boundary crossings.
  for(const [r,o] of [[0,false],[3,true],[1,true]]){
    const a=optimizer(nice(bags,tree,E,r,o),E);
    if(a.value!==b)throw Error(JSON.stringify({m,E,a,b,r,o}));
    check(6,E,a.edges,b);tests++;joins+=a.stats.joins;
  }
}
console.log(JSON.stringify({tests,joins,width:2,graphs:1<<P.length}));
