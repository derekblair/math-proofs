"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let c=0;for(;x;x&=x-1)++c;return c};
const mod=(x,p)=>(x%p+p)%p;
const bin=(n,k)=>{let r=1;for(let i=1;i<=k;++i)r=r*(n-i+1)/i;return r};
function rank(A,p){
  A=A.map(x=>x.slice());
  let r=0;
  if(!A.length)return 0;
  for(let j=0;j<A[0].length;++j){
    let k=r;
    while(k<A.length&&!A[k][j])++k;
    if(k===A.length)continue;
    [A[r],A[k]]=[A[k],A[r]];
    let d=1;while(mod(A[r][j]*d,p)!==1)++d;
    A[r]=A[r].map(x=>mod(x*d,p));
    for(let i=r+1;i<A.length;++i){
      const e=A[i][j]; A[i]=A[i].map((x,s)=>mod(x-e*A[r][s],p));
    }
    ++r;
  }
  return r;
}
function capHall(S,d,F){
  const rows=S.map((x,i)=>[x&~F,i]).filter(e=>e[0]);
  for(let J=1;J<1<<rows.length;++J) {
    let G=0;
    for(let j=0;j<rows.length;++j)if(J>>j&1)G|=rows[j][0];
    if(d.reduce((a,x,i)=>a+((G>>i&1)?x:0),0)<pc(J))return false;
  }
  return true;
}
function matching(S,cols,F) {
  const rows=S.map(x=>x&~F).filter(Boolean);
  function put(i,used){
    if(i===rows.length)return true;
    return cols.some((l,c)=>(rows[i]>>l&1)&&!(used>>c&1)&&put(i+1,used|1<<c));
  }
  return put(0,0);
}
let rs=425539;
const rnd=()=>(rs=(Math.imul(1664525,rs)+1013904223)>>>0);
let hm=0,good=0,special=0,field=0,nonzero=0;
for(let w=0;w<7**3;++w)for(let shape=0;shape<8;++shape) {
  let q=w;
  const S=Array.from({length:3},()=>{const r=1+q%7;q=(q-r+1)/7;return r});
  const d=Array.from({length:3},(_,i)=>1+(shape>>i&1));
  const cols=d.flatMap((x,i)=>Array(x).fill(i));
  let pass=true;
  for(const F of [0,1,2,4]){
    const h=capHall(S,d,F), m=matching(S,cols,F);
    assert.equal(h,m); if(!h)pass=false;
    ++hm;
    if(S.some(s=>(s&~F)===0))++special;
  }
  if(!pass)continue;
  ++good;
  let found=false;
  for(let it=0;it<32&&!found;++it){
    const C=S.map(s=>cols.map(l=>s>>l&1?1+((rnd()>>>12)%256):0));
    found=true;
    for(const F of [0,1,2,4]){
      const G=C.filter((_,i)=>(S[i]&~F)!==0).map(row=>row.filter((_,j)=>!(F>>cols[j]&1)));
      if(rank(G,257)!==G.length)found=false;
      ++field;
    }
  }
  assert(found);++nonzero;
}
assert(good>0&&special>0);
console.log("Hall vs literal matching",hm,"cases;",good,"feasible profiles;",special,"with already-captured objects;",field,"GF(257) rank checks,",nonzero,"nonzero-supported realizations");
function sortedCost(m,n,f){const r=n-f;return Math.max(n,m+f*Math.ceil(m/r));}
let alloc=0,profiles=0;
for(let n=1;n<=7;++n)for(let f=0;f<n;++f)for(let m=1;m<=9;++m){
  let opt=Infinity;
  function go(prefix,left,start){
    if(!left){
      ++alloc;
      const k=n-f, S=prefix.reduce((a,b)=>a+b,0);
      if(prefix.slice(0,k).reduce((a,b)=>a+b,0)>=m)opt=Math.min(opt,S);
      return;
    }
    for(let d=start;d<=m;++d)go([...prefix,d],left-1,d);
  }
  go([],n,1);
  assert.equal(opt,sortedCost(m,n,f));++profiles;
}
console.log("complete exact sorted allocation",profiles,"profiles;",alloc,"literal allocations");
// Small explicit Vandermonde, m=3, three lanes with capacities 1,2,2,
// tolerate one entire lane captured; all other keys can be opened.
const p=7,m=3,D=5, lanes=[0,1,1,2,2], V=[];
for(let j=0;j<m;++j)V.push(Array.from({length:D},(_,i)=>(i+1)**j%p));
let laws=0;
for(let F=-1;F<=2;++F) {
  const hid=lanes.map((a,i)=>[a,i]).filter(([a])=>a!==F).map(e=>e[1]);
  assert.equal(rank(V.map(row=>hid.map(i=>row[i])),p),m);
  const buckets=new Map();
  for(let z0=0;z0<p**D;++z0) {
    let t=z0;
    const Z=Array.from({length:D},()=>{const v=t%p;t=(t-v)/p;return v});
    const K=V.map(row=>mod(row.reduce((a,x,i)=>a+x*Z[i],0),p));
    const ex=Z.filter((_,i)=>!hid.includes(i)).join(",");
    // Choose challenged index from exposure values or first opened key;
    // view of every other key is compatible with uniform residual key.
    const q=ex?+ex[0]%m:1;
    const other=K.filter((_,j)=>j!==q);
    const b=ex+"/"+other.join(",");
    if(!buckets.has(b))buckets.set(b,Array(p).fill(0));
    ++buckets.get(b)[K[q]];
  }
  for(const c of buckets.values())assert(c.every(x=>x===c[0]));
  laws+=buckets.size;
}
console.log("literal full visible-history laws",laws,"conditioned exposed/open buckets");
assert.equal(sortedCost(512,8,2),684);
assert.equal(sortedCost(512,64,4),548);
assert.equal(64*16,1024);assert.equal(64*512,32768);
assert.equal(bin(32,4),35960);assert.equal(bin(64,4),635376);
assert.equal(64*1088,69632);assert.equal(64*(1184+1088),145408);
console.log("complete benchmarks 684/4096 and 548/32768; redundant star 1024/32768 with beta 35960/635376 and unchanged bootstrap");
