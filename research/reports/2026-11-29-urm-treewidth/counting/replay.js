const {counter}=require("./counter");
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
 const out=Array((n>>1)+1).fill(0n);const A=Array.from({length:n},()=>[]);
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
  if(w%2===0&&perfect(S)===1)out[w/2]++;
 }
 return out;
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
function check(n,E,T){
 const a=counter(T,E), b=bruteURM(n,E);
 if(a.coefficients.length>b.length||b.some((v,i)=>v!==(a.coefficients[i]??0n)))
   throw Error(JSON.stringify({n,E,a,b},(_,v)=>typeof v==="bigint"?String(v):v));
 return a.stats;
}
const bags=[[0,1,2],[0,1,3],[0,1,4],[0,1,5]], tree=[[0,1],[0,2],[0,3]];
const P=[[0,1],...[2,3,4,5].flatMap(j=>[[0,j],[1,j]])];
let C={tests:0,records:0,joins:0};
function acc(n,E,T){let s=check(n,E,T);C.tests++;C.records+=s.records;C.joins+=s.joins;}
for(let m=0;m<1<<P.length;m++){
 let E=P.filter((_,i)=>(m>>i&1)!==0);acc(6,E,nice(bags,tree,E,0,false));acc(6,E,nice(bags,tree,E,3,true));
}
const randomCount=Number(process.argv[2]??50);
for(let i=0;i<randomCount;i++){
 const {n,E,T}=make(4+rng(4));acc(n,E,T);
}
const twoTriangles=[[0,1],[0,2],[0,3],[2,3],[1,4],[1,5],[4,5]];
acc(6,twoTriangles,nice([[0,1],[0,2,3],[1,4,5]],[[0,1],[0,2]],twoTriangles,0,false));
acc(0,[],{k:"leaf",B:[]});
console.log(JSON.stringify(C));
function bruteRestricted(n,E,R,F){
 let count=0n,best=-1,ways=0n,out=Array(1+(n>>1)).fill(0n);
 function choose(i,V,k){
  if(i===E.length){
   function pm(X){if(!X)return 1;let s=0;const u=Math.clz32(X&-X)^31;
    for(const [a,b] of E){const v=a===u?b:b===u?a:-1;if(v>=0&&(X>>v&1))s+=pm(X^(1<<u)^(1<<v));if(s>1)return s;}
    return s;
   }
   if(pm(V)!==1)return;count++;out[k]++;
   if(k>best){best=k;ways=0n;}if(k===best)ways++;
   return;
  }
  if(!R.has(i))choose(i+1,V,k);
  const [u,v]=E[i],B=(1<<u)|(1<<v);
  if(!F.has(i)&&!(V&B))choose(i+1,V|B,k+1);
 }
 choose(0,0,0);
 return {count,optimum:best<0?null:best,ways,out};
}
let constrained={tests:0,contradictions:0};
for(let t=0;t<200;t++){
 const {n,E,T}=make(4+rng(3));
 let R=new Set,F=new Set;for(let i=0;i<E.length;i++){
   if(rng(6)===0) R.add(i);if(rng(4)===0)F.add(i);
 }
 const x=bruteRestricted(n,E,R,F),A=counter(T,E,"total",R,F),B=counter(T,E,"maximum",R,F),C=counter(T,E,"spectrum",R,F);
 if(A.count!==x.count||B.optimum!==x.optimum||B.count!==x.ways||x.out.some((v,i)=>v!==(C.coefficients[i]??0n)))
   throw Error(JSON.stringify({n,E,A,B,C,x,r:[...R],f:[...F]},(_,v)=>typeof v==="bigint"?String(v):v));
 constrained.tests++;if(x.count===0n)constrained.contradictions++;
}
console.log(JSON.stringify(constrained));
