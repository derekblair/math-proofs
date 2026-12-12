const {optimizer}=require('./solver.js');
// Exact local transition replay for ranked Kotzig certificates.
// Uses numeric rank realizations, not the complexity-bounded symbolic enumerator.
let seed=87338;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;}
function make(N){
 let n=0,E=[],mask=new Set,sizes={leaf:0,iv:0,fv:0,e:0,j:0};
 function node(k,B,a=null,b=null,e=-1){sizes[k]++;return {k,B,a,b,e,inside:null};}
 function extend(T,B){
  while(T.B.some(v=>!B.includes(v)))T=node('fv',T.B.filter(v=>v!==T.B.find(v=>!B.includes(v))),T);
  for(let v of B)if(!T.B.includes(v))T=node('iv',[...T.B,v].sort((a,b)=>a-b),T);
  return T;
 }
 function rec(B,d){
  if(d===0||n>=N){return extend(node('leaf',[]),B);}
  let C=[...B], z=Math.min(N-n,1+rng(2));
  while(z--){if(C.length>=4)C.splice(rng(C.length),1);C.push(n++);}
  let a=extend(rec(C,d-1),C),T=a;
  if(rng(3)!==0){let b=extend(rec(C,d-1),C);T=node('j',C,a,b);}
  for(let u of C)for(let v of C)if(u<v&&rng(3)!==0){
   let id=u*N+v;if(mask.has(id))continue;
   mask.add(id);E.push([u,v]);T=node('e',C,T,null,E.length-1);
  }
  return extend(T,B);
 }
 let T=rec([],5);
 return {E,T,n,sizes};
}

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
const count=+(process.argv[2]??20),dim=+(process.argv[3]??2),N=+(process.argv[4]??7);
let aggregate={calls:0,merges:0,joins:0,records:0,graphs:count,nonbip:0};
for(let k=0;k<count;k++){
 const {E,T,n}=make(3+rng(N-2)); 
 const full=(x)=>Math.max(x.B.length,x.a?full(x.a):0,x.b?full(x.b):0);
 if(full(T)>dim+1){k--;continue;}
 if(E.some(([a,b])=>E.some(([c,d])=>c===b&&E.some(([e,f])=>e===a&&f===d))))aggregate.nonbip++;
 const z=optimizer(T,E),b=bruteURM(n,E);
 if(z.value!==b)throw Error(JSON.stringify({k,E,n,z,b}));
 check(n,E,z.edges,z.value);
 for(const k in z.stats)aggregate[k]+=z.stats[k];
}
console.log(JSON.stringify(aggregate));
function fixtures(){
  function nice(bags,tree,E){
    const adj=bags.map(()=>[]),own=bags.map(()=>[]);
    for(const [a,b] of tree){adj[a].push(b);adj[b].push(a);}
    E.forEach(([u,v],i)=>{
      const a=bags.findIndex(B=>B.includes(u)&&B.includes(v));if(a<0)throw Error('missing edge bag');own[a].push(i);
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
    return coercion(go(0,-1),[]);
  }
  const A=[
    [0,[[]],[],[],0],
    [4,[[0,1,2],[0,2,3]],[[0,1]],[[0,1],[1,2],[2,3],[0,3]],1],
    [6,[[0,1],[0,2,3],[1,4,5]],[[0,1],[0,2]],[[0,1],[0,2],[0,3],[2,3],[1,4],[1,5],[4,5]],3],
    [6,[[0,1,2,3],[2,3,4,5]],[[0,1]],[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[2,4],[3,4],[2,5],[3,5],[4,5]],2],
  ];
  for(const [n,bags,tree,E,expected] of A){
    const z=optimizer(nice(bags,tree,E),E),b=bruteURM(n,E);
    if(z.value!==b||b!==expected)throw Error(JSON.stringify({n,E,z,b,expected}));
    check(n,E,z.edges,z.value);
  }
  return A.length;
}
console.log(JSON.stringify({deterministic_fixtures:fixtures()}));
