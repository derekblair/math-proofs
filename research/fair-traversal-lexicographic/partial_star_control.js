"use strict";
const assert = require("node:assert/strict");
const range=n=>Array.from({length:n},(_,i)=>i);
const key=(u,v)=>u<v?u+","+v:v+","+u;
const pairs=n=>range(n).flatMap(u=>range(n).filter(v=>v>u).map(v=>[u,v]));
const complete=(n,off=0)=>pairs(n).map(e=>e.map(v=>v+off));
const bip=n=>range(n).flatMap(u=>range(n).map(v=>[u,n+v]));
const cube=b=>range(2**b).flatMap(u=>range(b).map(j=>u^(1<<j)).filter(v=>u<v).map(v=>[u,v]));
const cyc=(n,steps)=>pairs(n).filter(([u,v])=>steps.includes(Math.min(v-u,n-v+u)));
const twin=(n,w)=>[...complete(n),...complete(n,n),...range(n).map(u=>[u,n+u])];
function connected(n,E,S=[]){
  const absent=new Set(S),adj=range(n).map(()=>[]);
  for(const [u,v] of E)if(!absent.has(u)&&!absent.has(v)){adj[u].push(v);adj[v].push(u);}
  const r=range(n).find(x=>!absent.has(x)); if(r===undefined)return false;
  const q=[r],seen=new Set(q);
  for(let i=0;i<q.length;i++)for(const v of adj[q[i]])if(!seen.has(v)){seen.add(v);q.push(v);}
  return seen.size===n-absent.size;
}
function simple(n,E){
  const seen=new Set();
  for(const [u,v] of E){assert(u!==v && u>=0 && v>=0 && u<n && v<n);assert(!seen.has(key(u,v)));seen.add(key(u,v));}
  return seen;
}
function findSet(n,E,want){
  const adj=range(n).map(()=>new Set());
  E.forEach(([u,v])=>{adj[u].add(v);adj[v].add(u);});
  function go(next,S){
    if(S.length===want)return connected(n,E,S)?S:null;
    for(let v=next;v<=n-(want-S.length);v++)if(S.every(u=>!adj[u].has(v))){
      const t=go(v+1,[...S,v]);if(t)return t;
    }
    return null;
  }
  const S=go(0,[]);assert(S);return S;
}
function euler(n,E){
  const adj=range(n).map(()=>[]);
  E.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
  assert(adj.every(b=>b.length>0&&b.length%2===0));
  const used=new Set(),stack=[0],out=[];
  while(stack.length){
    const bucket=adj[stack.at(-1)];
    while(bucket.length&&used.has(bucket.at(-1)[1]))bucket.pop();
    if(!bucket.length)out.push(stack.pop());
    else{const [v,i]=bucket.pop();used.add(i);stack.push(v);}
  }
  assert.equal(used.size,E.length);assert.equal(out[0],out.at(-1));
  return out.slice(0,-1).reverse();
}
function oneMatching(m,H,size,seed){
  const order=shuffled(H,seed);
  function rec(i,M,used){
    if(M.length===size)return M;
    for(let j=i;j<order.length;j++){
      const [u,v]=order[j];
      if(used.has(u)||used.has(v))continue;
      const got=rec(j+1,[...M,[u,v]],new Set([...used,u,v]));if(got)return got;
    }
    return null;
  }
  const M=rec(0,[],new Set());assert(M);return M;
}
function shuffled(A,seed){
  const B=A.slice();let s=seed>>>0;
  for(let i=B.length-1;i>0;i--){s=(Math.imul(1664525,s)+1013904223)>>>0;const j=s%(i+1);[B[i],B[j]]=[B[j],B[i]];}
  return B;
}
const fixture=[
  ["square C9",9,cyc(9,[1,2])],
  ["square C35",35,cyc(35,[1,2])],
  ["square C49",49,cyc(49,[1,2])],
  ["nonbipartite torus 5x7",35,cyc(35,[5,7])],
  ["other 41-circulant",41,cyc(41,[2,7])],
];
let edges=0,vertices=0,cycles=0;
for(const [label,n,F] of fixture){
  simple(n,F);
  const stars=range(n).map(v=>range(F.length).filter(j=>F[j].includes(v)));
  assert(stars.every(s=>s.length===4));
  const number=new Map(F.map((e,j)=>[key(...e),j]));
  const A=stars.flatMap(S=>pairs(4).map(([a,b])=>[S[a],S[b]]));
  const allG=simple(F.length,A);
  // Deterministic maximal independent set, with no connectivity condition.
  const S=[];
  for(let u=0;u<n;u++)if(S.every(v=>!number.has(key(u,v))))S.push(u);
  assert(5*S.length>=n);
  for(let v=0;v<n;v++){
    const all=range(n).filter(t=>S.some(u=>(u+t)%n===v));
    assert.equal(all.length,S.length);
    for(const [i,j] of pairs(4)){
      let hit=0;
      for(const t of all)for(let o=0;o<4;o++)if(o!==i&&o!==j)hit++;
      assert.equal(hit*10,20*S.length);
      edges++;
    }
  }
  for(const [u,v] of F){
    let hit=0;
    for(const t of range(n)){
      const ss=new Set(S.map(w=>(w+t)%n));
      assert(!(ss.has(u)&&ss.has(v)));
      for(const w of [u,v])if(ss.has(w))for(let o=0;o<4;o++){
        if(stars[w][o]!==number.get(key(u,v)))hit++;
      }
    }
    assert.equal(hit*10,60*S.length);
    vertices++;
  }
  for(let trial=0;trial<24;trial++){
    const ss=new Set(S.map(w=>(w+trial)%n));
    const cut=new Set(),affected=new Set();
    for(const w of ss){
      const U=stars[w].filter((x,j)=>j!==(trial+w)%4);
      for(const x of U){assert(!affected.has(x));affected.add(x);}
      for(const [i,j] of pairs(3))cut.add(key(U[i],U[j]));
    }
    const G=A.filter(([u,v])=>!cut.has(key(u,v)));
    assert(connected(F.length,G));
    const V=euler(F.length,G);
    const paths=F.map((_,u)=>{
      const P=shuffled([0,1,2],121+u+29*trial);
      return affected.has(u)?[[P[0],P[1]],[P[2]]]:P.map(x=>[x]);
    });
    const X=V.flatMap(u=>paths[u].pop().map(x=>[u,x]));
    assert(paths.every(P=>!P.length));
    assert.equal(X.length,F.length*3);
    assert.equal(new Set(X.map(x=>x.join(","))).size,X.length);
    for(let j=0;j<X.length;j++){
      const [[u,x],[v,y]]=[X[j],X[(j+1)%X.length]];
      assert(u===v?x!==y:allG.has(key(u,v)),label);
    }
    cycles++;
  }
}
console.log(JSON.stringify({roots:fixture.length,exactBaseEdgeMarginals:edges,exactAffectedVertexMarginals:vertices,literalCycles:cycles}));
