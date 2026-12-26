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
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
const lcm=(a,b)=>a/gcd(a,b)*b;
function bic(k){return [k+3,range(k).flatMap(u=>range(3).map(v=>[u,k+v]))];}
function makeComponent(L,R,seed){
  assert.equal(L.reduce((a,b)=>a+b,0),R.reduce((a,b)=>a+b,0));
  const stub=R.flatMap((v,r)=>Array(v).fill(L.length+r)),n=L.length+R.length;
  for(let z=0;z<50000;z++){
    const q=shuffled(stub,seed+z*3121);
    let i=0;const E=L.flatMap((a,u)=>q.slice(i,i+=a).map(v=>[u,v]));
    if(new Set(E.map(e=>key(...e))).size!==E.length||!connected(n,E))continue;
    if(E.some((_,i)=>!connected(n,E.filter((_,j)=>i!==j))))continue;
    return [n,E];
  }
  assert.fail("stub fixture construction");
}
function withArticulation(k,[a,b]){
  function piece(s){
    let h=1;while((k*h+s)%3!==0||(k*h+s)/3<k)h++;
    return makeComponent(Array((k*h+s)/3).fill(3),[...Array(h).fill(k),s],1973+k*991+s);
  }
  const [n,E]=piece(a),[m,F]=piece(b);
  const E2=F.map(([u,v])=>[u+n,v===m-1?n-1:v+n]);
  return [n+m-1,[...E,...E2]];
}
function withBridge(){
  const A=makeComponent([2,...Array(6).fill(3)],Array(4).fill(5),956),
        B=makeComponent(Array(8).fill(3),[...Array(4).fill(5),4],353);
  return [A[0]+B[0],[...A[1],...B[1].map(e=>e.map(v=>v+A[0])),[0,A[0]+B[0]-1]]];
}
function groups(n,E,S,v){
  const A=range(n).map(()=>[]);
  for(const [u,w] of E)if(u!==v&&w!==v){A[u].push(w);A[w].push(u);}
  const C=Array(n).fill(-1);
  for(const u of range(n))if(u!==v&&C[u]===-1){
    const Q=[u];C[u]=u;
    for(let j=0;j<Q.length;j++)for(const w of A[Q[j]])if(C[w]===-1){C[w]=u;Q.push(w);}
  }
  const P=new Map();
  for(const [j,i] of S.entries()){
    const w=E[i].find(u=>u!==v),c=C[w];
    if(!P.has(c))P.set(c,[]);
    P.get(c).push(j);
  }
  return [...P.values()].sort((a,b)=>a.length-b.length);
}
function rank(masks){
  const A=new Map();
  for(let z of masks){
    while(z){
      const d=31-Math.clz32(z);
      if(!A.has(d)){A.set(d,z);break;}
      z^=A.get(d);
    }
  }
  return A.size;
}
function projection(B,S){
  return B.map(z=>S.reduce((r,i,j)=>r+(z&(1n<<BigInt(i))?1<<j:0),0));
}
function controlPort(k,P){
  const bits=P.map(a=>a.reduce((s,i)=>s|(1<<i),0));
  const chosen=range(1<<k).filter(z=>bits.every(h=>pop(z&h)%2===0));
  const sc=range(k-1).filter(j=>j%2&&j>0).reduce(lcm,1);
  const D=chosen.length*sc;
  const L=range(k).map(()=>Array(k).fill(0));
  for(const z of chosen){
    const c=pop(z);
    if(c===0)continue;
    assert.equal(sc%(c-1),0);
    for(const [i,j] of pairs(k))if((z>>i&1)&&(z>>j&1))L[i][j]=L[j][i]+=sc/(c-1);
  }
  assert(L.every(A=>A.reduce((x,y)=>x+y,0)*2===D));
  assert(L.every(A=>A.every(t=>4*t<=D)));
  const XD=D*(k-3),XN=range(k).map(i=>range(k).map(j=>i===j?0:2*(D-4*L[i][j])));
  assert(XN.every(A=>A.reduce((x,y)=>x+y,0)===2*XD));
  for(let z=1;z<(1<<k)-1;z++){
    const cross=pairs(k).filter(([i,j])=>((z>>i)^(z>>j))&1);
    const v=cross.reduce((s,[i,j])=>s+XN[i][j],0);
    assert(v>=2*XD);
    if(k>=7)assert(cross.every(([i,j])=>2*XN[i][j]<=XD));
  }
  if(P.length===1)assert(pairs(k).every(([i,j])=>XN[i][j]*(k-1)===2*XD));
  else {
    // The replay fixtures' two groups have sizes 2 and k−2.
    // A uniform relabeling of the two possible adjacency patterns has
    // these exact marginals: A-A probability s, cross (4−2s)/(2b),
    // and B-B (k−4+s)/binom(b,2).
    assert.equal(P.length,2);assert.equal(P[0].length,2);
    const [u,v]=P[0],W=P[1],s=XN[u][v];
    for(const i of P[0])for(const j of W)assert.equal(XN[i][j]*(2*W.length),4*XD-2*s);
    for(const [i,j] of pairs(W.length))assert.equal(XN[W[i]][W[j]]*W.length*(W.length-1),2*((k-4)*XD+s));
  }
  return {r:L,den:D,x:XN,xd:XD,controls:chosen.length};
}

const fixtures=[
  ["K5,3",5,bic(5),false],["K7,3",7,bic(7),false],
  ["K9,3",9,bic(9),false],["articulation k5",5,withArticulation(5,[2,3]),false],
  ["articulation k7",7,withArticulation(7,[2,5]),false],
  ["bridge k5",5,withBridge(),true],
];
let roots=0,artic=0,local=0,portPairs=0,edgeM=0,vertexM=0,cycleCount=0,bridgeControls=0;
for(const [label,k,[n,F],bridge] of fixtures){
  simple(n,F);
  const N=F.length,m=(k+1)/2;
  const stars=range(n).map(v=>range(N).filter(j=>F[j].includes(v)));
  assert(F.every(([u,v])=>stars[u].length+stars[v].length===k+3));
  const base=stars.flatMap(S=>pairs(S.length).map(([i,j])=>[S[i],S[j]]));
  const allowed=simple(N,base);
  const bridgeIds=range(N).filter(i=>!connected(n,F.filter((_,j)=>i!==j)));
  assert.equal(Boolean(bridgeIds.length),bridge,label);
  if(bridge){
    for(const i of bridgeIds){
      assert(!connected(N,base,[i]));
      const [u,v]=F[i],lo=stars[u].length===3?u:v;
      const a=stars[lo].filter(j=>j!==i);
      const Q=a.slice(),T=new Set(Q);
      for(let j=0;j<Q.length;j++)for(const [x,y] of base){
        const w=x===Q[j]?y:y===Q[j]?x:-1;
        if(w>=0&&w!==i&&!T.has(w)){T.add(w);Q.push(w);}
      }
      assert.equal(base.filter(([x,y])=>T.has(x)!==T.has(y)).length,2);
      bridgeControls++;
    }
    continue;
  }
  roots++;
  const B=cycleBasis(n,F);
  const P=stars.map((s,v)=>groups(n,F,s,v));
  const verify=P.map((g,v)=>{
    const d=stars[v].length,R=projection(B,stars[v]);
    assert(g.every(x=>x.length>=2));
    const bits=g.map(a=>a.reduce((s,i)=>s|(1<<i),0));
    assert(R.every(z=>bits.every(h=>pop(z&h)%2===0)));
    assert.equal(rank(R),d-g.length);
    if(g.length>1){assert.equal(d,k);artic++;}
    if(d===3){
      assert.deepEqual(g.map(a=>a.length),[3]);
      let Z=new Set([0]);
      for(const z of R)Z=new Set([...Z,...[...Z].map(u=>u^z)]);
      assert.equal(Z.size,4);
      for(const [i,j] of pairs(3))assert.equal([...Z].filter(z=>(z>>i&1)&&(z>>j&1)).length,1);
      return null;
    }
    const M=controlPort(k,g);
    local+=M.controls;portPairs+=k*(k-1)/2;
    return M;
  });
  for(let delta=1;delta<m;delta++){
    if(m*delta%2)continue;
    const pDen=2*m*m+delta;
    assert(8*delta+(k-3)*delta<2*pDen);
    const steps=range(1+Math.floor(delta/2)).slice(1);
    if(delta%2)steps.push(m/2);
    const H=cyc(m,steps),hAllowed=simple(m,H);
    for(const [v,S] of stars.entries())for(const [i,j] of pairs(S.length)){
      if(verify[v]){
        const {r,den,x,xd}=verify[v];
        assert.equal(8*r[i][j]*xd+(k-3)*x[i][j]*den,2*den*xd);
      }
      edgeM++;
    }
    for(const [u,v] of F){
      assert.equal(4*delta+(k-3)*delta,2*m*delta);
      assert.equal(stars[u].length+stars[v].length-2,2*m);
      vertexM++;
    }
    for(let trial=0;trial<24;trial++){
      const mode=trial%3;
      const del=new Set(),lost=Array(N).fill(0);
      function drop(u,v){const id=key(u,v);assert(!del.has(id));del.add(id);lost[u]++;lost[v]++;}
      if(mode===1){
        const R=shuffled(range(B.length),7931+trial*971).filter((i,j)=>(i+2*j+trial)%3!==1);
        const z=R.reduce((x,i)=>x^B[i],0n);
        for(const [v,S] of stars.entries()){
          const A=shuffled(S.filter(i=>z&(1n<<BigInt(i))),trial*349+v*117+9);
          assert.equal(A.length%2,0);
          for(let j=0;j<A.length;j+=2)drop(A[j],A[j+1]);
        }
      }else if(mode===2){
        for(const [v,S] of stars.entries())if(verify[v]){
          const a=shuffled(P[v][0],2791+v+trial*11),b=P[v][1]?shuffled(P[v][1],179+v*375+trial*97):[]
          const adjacent=b.length>0&&verify[v].x[a[0]][a[1]]>0&&(trial+v)%2===0;
          const O=!b.length?a:adjacent?[...a,...b]:[a[0],b[0],a[1],...b.slice(1)];
          assert.equal(O.length,k);
          for(let j=0;j<k;j++)drop(S[O[j]],S[O[(j+1)%k]]);
        }
      }
      assert(lost.every(x=>x===0||x===2));
      const G=base.filter(([u,v])=>!del.has(key(u,v)));
      assert(connected(N,G));
      const V=euler(N,G);
      const X=F.map((_,i)=>{
        const M=oneMatching(m,H,lost[i]/2,179+trial*9+i*123);
        const used=new Set(M.flat());
        return shuffled([...M,...range(m).filter(v=>!used.has(v)).map(v=>[v])],trial*11+i*37);
      });
      const Y=V.flatMap(v=>{const a=X[v].pop();assert(a);return a.map(i=>[v,i]);});
      assert(X.every(v=>v.length===0));
      assert.equal(Y.length,N*m);
      assert.equal(new Set(Y.map(x=>x.join(","))).size,Y.length);
      for(let j=0;j<Y.length;j++){
        const [[u,x],[v,y]]=[Y[j],Y[(j+1)%Y.length]];
        assert(u===v?hAllowed.has(key(x,y)):allowed.has(key(u,v)),label);
      }
      cycleCount++;
    }
  }
}
console.log(JSON.stringify({bridgelessRoots:roots,highArticulationFixtures:artic,localEvenProfiles:local,starPairChecks:portPairs,exactEdgeMarginals:edgeM,exactAffectedMarginals:vertexM,literalCycles:cycleCount,bridgeCutControls:bridgeControls}));
