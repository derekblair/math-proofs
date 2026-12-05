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
const P=pairs(5),petersen=pairs(10).filter(([i,j])=>P[i].every(v=>!P[j].includes(v)));
function generalizedPetersen(n,j){
  const E=[];
  for(const u of range(n))E.push([u,(u+1)%n],[u,n+u],[n+u,n+(u+j)%n]);
  return E;
}
function bridgeRoot(){
  const K=complete(4).filter(([u,v])=>u!==0||v!==1).concat([[0,4],[1,4]]);
  return [...K,...K.map(e=>e.map(x=>x+5)),[4,9]];
}
const swCube=cube(3).filter(([u,v])=>!(u===0&&v===1)&&!(u===6&&v===7))
  .concat([[0,6],[1,7]]);
const fixture=[
  ["K4",4,complete(4),false],["K33",6,bip(3),false],["cube",8,cube(3),false],
  ["Petersen",10,petersen,false],["dodecahedral",20,generalizedPetersen(10,2),false],
  ["switched cube",8,swCube,false],["bridge root",10,bridgeRoot(),true],
];
function cycleBasis(n,E){
  const A=range(n).map(()=>[]);
  for(const [i,[u,v]] of E.entries()){A[u].push([v,i]);A[v].push([u,i]);}
  const tree=new Set(),rootPath=Array(n).fill(null),Q=[0];rootPath[0]=0n;
  for(let j=0;j<Q.length;j++)for(const [v,i] of A[Q[j]])if(rootPath[v]===null){
    rootPath[v]=rootPath[Q[j]]^(1n<<BigInt(i));tree.add(i);Q.push(v);
  }
  assert.equal(Q.length,n);
  return E.map(([u,v],i)=>tree.has(i)?null:rootPath[u]^rootPath[v]^(1n<<BigInt(i)))
    .filter(x=>x!==null);
}
function expand(G,N,del,active,trial){
  const B=G.filter(([u,v])=>!del.has(key(u,v)));
  assert(connected(N,B));
  const V=euler(N,B);
  const visits=Array(N).fill(0);
  for(const v of V)visits[v]++;
  assert(range(N).every(v=>visits[v]===(active[v]?1:2)));
  const path=range(N).map(i=>(trial+i)%2?[1,0]:[0,1]);
  const X=V.flatMap(v=>active[v]?path[v].splice(0,2).map(x=>[v,x]):[[v,path[v].shift()]]);
  assert.equal(X.length,2*N);
  assert.equal(new Set(X.map(v=>v.join(","))).size,2*N);
  const allowed=simple(N,B);
  for(let i=0;i<X.length;i++){
    const [u,a]=X[i], [v,b]=X[(i+1)%X.length];
    if(u===v)assert(active[u]&&a!==b);else assert(allowed.has(key(u,v)));
  }
  return X;
}
let roots=0,spaces=0,edgeM=0,cornerM=0,cycles=0,negative=0,bridges=0;
for(const [label,n,F,hasBridge] of fixture){
  simple(n,F);
  const stars=range(n).map(u=>range(F.length).filter(j=>F[j].includes(u)));
  assert(stars.every(s=>s.length===3));
  const N=F.length,G=stars.flatMap(s=>pairs(3).map(([i,j])=>[s[i],s[j]]));
  simple(N,G);
  const cut=range(N).filter(i=>!connected(n,F.filter((_,j)=>i!==j)));
  assert.equal(cut.length>0,hasBridge);
  const basis=cycleBasis(n,F);assert.equal(basis.length,N-n+1);
  const masks=[0n];
  for(const b of basis)masks.push(...masks.map(x=>x^b));
  assert.equal(new Set(masks).size,masks.length);
  const eCnt=Array(N).fill(0),cCnt=Array(G.length).fill(0);
  for(const [trial,z] of masks.entries()){
    const active=range(N).map(i=>Boolean(z&(1n<<BigInt(i))));
    for(let i=0;i<N;i++)if(active[i])eCnt[i]++;
    const del=new Set();
    let j=0;
    for(const s of stars){
      assert(s.filter(i=>active[i]).length%2===0);
      for(const [i,k] of pairs(3)){
        if(active[s[i]]&&active[s[k]]){cCnt[j]++;del.add(key(s[i],s[k]));}
        j++;
      }
    }
    if(!hasBridge){expand(G,N,del,active,trial);cycles++;}
  }
  if(!hasBridge){
    roots++;spaces+=masks.length;
    assert(eCnt.every(c=>c*2===masks.length));
    assert(cCnt.every(c=>c*4===masks.length));
    edgeM+=N;cornerM+=G.length;
    // Apply thinning factor 4/9 and verify the final edge probabilities.
    assert(eCnt.every(c=>4*c===2*masks.length));
    assert(cCnt.every(c=>9*masks.length-4*c===8*masks.length));
  }else{
    negative++;bridges+=cut.length;
    for(const e of cut){
      assert.equal(eCnt[e],0);
      assert(!connected(N,G,[e]));
      const L=range(N).filter(i=>i!==e),A=[L[0]],used=new Set(A);
      for(let i=0;i<A.length;i++)for(const [u,v] of G){
        const w=u===A[i]?v:v===A[i]?u:-1;
        if(w!==-1&&w!==e&&!used.has(w)){used.add(w);A.push(w);}
      }
      const B=L.filter(u=>!used.has(u));
      assert(A.length&&B.length);
      assert(!G.some(([u,v])=>used.has(u)&&B.includes(v)||used.has(v)&&B.includes(u)));
      const Y=expand(G,N,new Set(),Array(N).fill(false),0);
      const touches=[0,0];
      for(let i=0;i<Y.length;i++){
        const [u]=Y[i],[v]=Y[(i+1)%Y.length];
        assert(!(u===e&&v===e));
        if((u===e)!==(v===e))touches[used.has(u===e?v:u)?0:1]++;
      }
      assert.deepEqual(touches,[2,2]);
    }
  }
}
console.log(JSON.stringify({bridgelessRoots:roots,cycleSpaceSamples:spaces,edgeMarginals:edgeM,cornerMarginals:cornerM,literalHamiltonCycles:cycles,bridgeRoots:negative,bridgeControls:bridges}));
