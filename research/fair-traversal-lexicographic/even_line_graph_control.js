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
const controls=[
  ["K4",4,complete(4)],["K33",6,bip(3)],["cube",8,cube(3)],["Petersen",10,petersen],
  ["K5",5,complete(5)],["K44",8,bip(4)],["four-cube",16,cube(4)],
  ["two K4",8,twin(4)],["K6",6,complete(6)],["K55",10,bip(5)],
  ["K7",7,complete(7)],["K66",12,bip(6)],["K77",14,bip(7)],
  ["two K5",10,twin(5)],["K9",9,complete(9)],
];
let cases=0,positive=0,cycles=0,disc=0;
for(const [label,n,F] of controls){
  simple(n,F);
  const stars=range(n).map(v=>range(F.length).filter(j=>F[j].includes(v)));
  const k=stars[0].length,m=k-1;
  assert(stars.every(s=>s.length===k));
  const G=stars.flatMap(s=>pairs(k).map(([i,j])=>[s[i],s[j]]));
  const allG=simple(F.length,G);
  const fiberExamples=[];
  for(let d=0;d<m;d++)if(m*d%2===0){
    const steps=range(1+Math.floor(d/2)).slice(1);
    if(d%2)steps.push(m/2);
    fiberExamples.push([d,cyc(m,steps)]);
  }
  if(m===6)fiberExamples.push([2,[...complete(3),...complete(3,3)]]);
  if(m===8)fiberExamples.push([3,[...complete(4),...complete(4,4)]]);
  for(const [d,H] of fiberExamples){
    const allH=simple(m,H);
    assert(range(m).every(u=>H.filter(e=>e.includes(u)).length===d));
    cases++;if(d)positive++;if(d&&!connected(m,H))disc++;
    const a=Math.ceil(d/2);
    const S=d?findSet(n,F,Math.ceil(n*m*d/(2*a*(2*m*m+d)))):[];
    if(d)assert(n*m*d<=S.length*2*a*(2*m*m+d));
    for(let i=0;i<12;i++){
      const removal=new Set();
      for(const v of S){
        const star=shuffled(stars[v],1234+179*i+53*v);
        for(let j=0;j<k;j++)for(let t=1;t<=a;t++)removal.add(key(star[j],star[(j+t)%k]));
      }
      assert.equal(removal.size,S.length*k*a);
      const base=G.filter(([u,v])=>!removal.has(key(u,v)));
      assert(connected(F.length,base));
      const visits=euler(F.length,base);
      const remaining=F.map(([u,v],id)=>{
        const nPairs=S.includes(u)||S.includes(v)?a:0;
        const M=oneMatching(m,H,nPairs,123+i*701+id*21);
        const used=new Set(M.flat());
        return shuffled([...M,...range(m).filter(j=>!used.has(j)).map(j=>[j])],351+i*19+id*23)
          .map((t,j)=>(i+j+id)%2?t.slice().reverse():t);
      });
      const expanded=visits.flatMap(v=>{const path=remaining[v].pop();assert(path);return path.map(i=>[v,i]);});
      assert(remaining.every(x=>!x.length));
      assert.equal(expanded.length,m*F.length);
      assert.equal(new Set(expanded.map(e=>e.join(","))).size,expanded.length);
      for(let j=0;j<expanded.length;j++){
        const [[u,x],[v,y]]=[expanded[j],expanded[(j+1)%expanded.length]];
        assert(u===v?allH.has(key(x,y)):allG.has(key(u,v)),label);
      }
      cycles++;
    }
  }
}
console.log(JSON.stringify({roots:controls.length,cases,positive,disconnectedPositive:disc,literalCycles:cycles}));
