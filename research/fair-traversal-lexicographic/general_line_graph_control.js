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
function reg(n,k){
  const s=range(1+Math.floor(k/2)).slice(1);
  if(k%2){assert(n%2===0);s.push(n/2);}
  const G=cyc(n,s),gkey=simple(n,G);
  function triCounts(E){
    const A=range(n).map(()=>new Set());
    for(const [u,v] of E){A[u].add(v);A[v].add(u);}
    return A.map(S=>pairs(S.size).filter(([a,b])=>A[[...S][a]].has([...S][b])).length);
  }
  for(const [i,j] of pairs(G.length)){
    const [a,b]=G[i],[c,d]=G[j];
    if(new Set([a,b,c,d]).size!==4||gkey.has(key(a,c))||gkey.has(key(b,d)))continue;
    const E=[...G.filter((_,r)=>r!==i&&r!==j),[a,c],[b,d]];
    if(connected(n,E)&&new Set(triCounts(E)).size>1)return E;
  }
  assert.fail("no non-vertex-transitive switch fixture");
}
function bip2(s,t){
  // Two complete bipartite pieces joined by a degree-preserving 2-switch.
  const n=2*(s+t),start=2*s;
  const E=range(2).flatMap(i=>range(s).flatMap(u=>range(t).map(v=>[i*s+u,start+i*t+v])));
  const R=E.filter(([u,v])=>!(u===0&&v===start)&&!(u===s&&v===start+t));
  R.push([0,start+t],[s,start]);
  assert(connected(n,R));return R;
}
const rnd=(i,n)=>shuffled(range(n),271+127*i);
const fixtures=[
  ["regular4",18,reg(18,4),4,null],["regular5",18,reg(18,5),5,null],
  ["regular6",20,reg(20,6),6,null],["regular7",20,reg(20,7),7,null],
  ["regular8",21,reg(21,8),8,null],["regular9",22,reg(22,9),9,null],
  ["regular11",24,reg(24,11),11,null],
  ["biregular4,4",16,bip2(4,4),null,8],
  ["biregular4,6",20,bip2(4,6),null,8],
  ["biregular4,10",28,bip2(4,10),null,8],
  ["biregular5,7",24,bip2(5,7),null,10],
  ["biregular5,9",28,bip2(5,9),null,10],
];
function coloring(n,E,k){
  const A=range(n).map(()=>[]);
  for(const [u,v] of E){A[u].push(v);A[v].push(u);}
  const C=[];
  for(const u of range(n)){
    const used=new Set(A[u].map(v=>C[v]));
    C[u]=range(k+1).find(i=>!used.has(i));
  }
  assert(E.every(([u,v])=>C[u]!==C[v]));
  return C;
}
let settings=0,positive=0,completePositive=0,edgeMarginals=0,vertexMarginals=0,cycles=0;
for(const [label,n,F,k,split] of fixtures){
  const sF=simple(n,F);
  const stars=range(n).map(u=>range(F.length).filter(j=>F[j].includes(u)));
  const deg=stars.map(s=>s.length);
  const m=(deg[F[0][0]]+deg[F[0][1]]-2)/2;
  assert(Number.isInteger(m)&&m>=3);
  assert(F.every(([u,v])=>deg[u]+deg[v]-2===2*m));
  const G=stars.flatMap(s=>pairs(s.length).map(([i,j])=>[s[i],s[j]]));
  const sG=simple(F.length,G);
  const C=k?coloring(n,F,k):range(n).map(u=>u<split?0:1);
  assert(F.every(([u,v])=>C[u]!==C[v]));
  for(let delta=0;delta<m;delta++){
    if(m*delta%2||(k===5&&delta===3))continue;
    const steps=range(1+Math.floor(delta/2)).slice(1);
    if(delta%2)steps.push(m/2);
    const H=cyc(m,steps);
    const sH=simple(m,H);
    const pDen=2*m*m+delta;
    const a=!delta?0:!k?1:Math.min(Math.ceil(delta/2),Math.floor((m-1)/2));
    const qDen=delta?2*a*pDen:1;
    const qNum=deg.map(k_i=>delta*k_i);
    const cLim=k?k+1:2;
    const classWeights=k?Array(cLim).fill(qNum[0]):[qNum[0],qNum[split]];
    assert(classWeights.reduce((x,y)=>x+y,0)<=qDen);
    assert(range(n).every(u=>classWeights[C[u]]===qNum[u]));
    for(let u=0;u<n;u++){
      const ki=deg[u];
      const deleteGraph=simple(ki,cyc(ki-1,range(a+1).slice(1)));
      // Enumerate all ordered placements of the two ports under a uniform permutation.
      const good=range(ki).flatMap(i=>range(ki).filter(j=>j!==i).map(j=>[i,j]))
        .filter(([i,j])=>deleteGraph.has(key(i,j))).length;
      assert.equal(qNum[u]*good*pDen,delta*qDen*ki*(ki-1));
      edgeMarginals+=ki*(ki-1)/2;
    }
    for(const [u,v] of F){
      const d0=deg[u],d1=deg[v];
      const nAff=qNum[u]*(d0-1)*d1+qNum[v]*(d1-1)*d0;
      const dAff=qDen*d0*d1;
      // p*m/a where a>0, else no affected vertex.
      assert.equal(nAff*pDen*a,delta*m*dAff);
      if(delta)assert.equal(nAff*a*pDen,2*sH.size*dAff);
      vertexMarginals++;
    }
    for(let seed=0;seed<9;seed++){
      const selected=!delta||seed===0?-1:(seed-1)%cLim;
      const del=new Set(),mark=new Set();
      if(selected!==-1)for(const u of range(n))if(C[u]===selected){
        const ki=deg[u],perm=shuffled(stars[u],9321+seed*761+u*353);
        for(let i=0;i<ki-1;i++){
          assert(!mark.has(perm[i]));mark.add(perm[i]);
          for(let j=1;j<=a;j++)del.add(key(perm[i],perm[(i+j)%(ki-1)]));
        }
      }
      const base=G.filter(([u,v])=>!del.has(key(u,v)));
      assert(connected(F.length,base));
      const X=euler(F.length,base);
      const paths=F.map((_,i)=>{
        const M=oneMatching(m,H,mark.has(i)?a:0,seed*227+i*233+1);
        const used=new Set(M.flat());
        return shuffled([...M,...range(m).filter(v=>!used.has(v)).map(v=>[v])],seed*113+i*109+3);
      });
      const Y=X.flatMap(u=>{const path=paths[u].pop();assert(path);return path.map(v=>[u,v]);});
      assert(paths.every(v=>!v.length));
      assert.equal(Y.length,F.length*m);
      assert.equal(new Set(Y.map(e=>e.join(","))).size,Y.length);
      for(let j=0;j<Y.length;j++){
        const [[u,x],[v,y]]=[Y[j],Y[(j+1)%Y.length]];
        assert(u===v?sH.has(key(x,y)):sG.has(key(u,v)),label);
      }
      cycles++;
    }
    settings++;if(delta)positive++;if(delta===m-1)completePositive++;
  }
}
console.log(JSON.stringify({roots:fixtures.length,nonVertexTransitiveRegular:7,settings,positive,completePositive,edgeMarginals,vertexMarginals,cycles}));
