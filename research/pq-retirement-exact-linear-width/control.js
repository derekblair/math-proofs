"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let s=0;for(;x;x&=x-1)++s;return s};
let rand=3833;
const next=()=>rand=(Math.imul(rand,1664525)+1013904223)>>>0;
function verify(n,cap,adj,free,w) {
  const vs=adj.length, degree=Array(n).fill(0), families=new Map();
  for(let i=0;i<vs;++i) if(pc(cap[i])>=2) families.set(cap[i],i);
  const minimal=[...families].filter(([x])=>![...families.keys()].some(y=>y!==x&&(x&y)===y));
  let nBig=0;
  for(const [x] of minimal){
    if(pc(x)>=3) ++nBig;
    for(let i=0;i<n;++i) if(x>>i&1) ++degree[i];
  }
  const used=new Set();
  let charged=0;
  for(let x=0;x<n;++x) if(degree[x]) {
    const E=Array.from({length:vs},()=>[]);
    const pv=Array(vs).fill(-1);
    for(const [mask,start] of minimal) if(mask>>x&1) {
      for(let r=start;r<vs-n;) {
        if(pv[r]<0) pv[r]=adj[r].find(y=>cap[y]>>x&1);
        assert(pv[r]>r);
        if(!E[pv[r]].includes(r))E[pv[r]].push(r);
        r=pv[r];
      }
    }
    for(let j=0;j<vs;++j) if(E[j].length>=2) {
      assert.equal(cap[j],1<<x);
      for(const p of E[j]) if(free[j]!==p) {
        const key=p*vs+j;
        assert(!used.has(key));
        used.add(key);
        ++charged;
      }
    }
  }
  assert(charged>=degree.reduce((a,x)=>a+Math.max(0,x-1),0));
  assert(charged<=w);
  const edges=new Set(minimal.map(([x])=>{const t=x&-x;x^=t;return t|(x&-x)}));
  let alpha=0, independent=0;
  for(let M=0;M<1<<n;++M) if([...edges].every(x=>(x&M)!==x)){
    ++independent;
    alpha=Math.max(alpha,pc(M));
    assert(cap.every(x=>pc(x)<2 || (x&M)!==x));
  }
  for(let k=1;k<=n;++k) assert(alpha*(k+1)*(k+2)>=(2*k+1)*n-w);
  return [nBig,charged,independent,pc((1<<n)-1)];
}
let sums=[0,0,0,0], cases=0;
for(let trial=0;trial<7200;++trial) {
  const n=1+((next()>>>19)%8),a=1+((next()>>>17)%20),m=n+a;
  const adj=Array.from({length:m},()=>[]),free=Array(m).fill(-1);
  let count=0;
  for(let j=1;j<m;++j) {
    const F=Math.min(j,a), q=next()>>>16;
    if(q%4!==0) {free[j]=q%F;adj[free[j]].push(j)}
    for(let i=0;i<F;++i) if(i!==free[j]&&trial%7!==0&&(next()>>>20)%25<4){
      adj[i].push(j);++count;
    }
  }
  const cap=Array(m).fill(0);
  for(let j=m-1;j>=0;--j){
    cap[j]=j>=a?1<<(j-a):0;
    for(const v of adj[j]) cap[j]|=cap[v];
  }
  const t=verify(n,cap,adj,free,count);
  t.forEach((x,i)=>sums[i]+=x);
  ++cases;
}
assert(sums[0]>0);
console.log("general reachability",cases,"DAGs;",sums[0],"non-pair clutter members;",sums[1],"distinct charges;",sums[2],"independent cut occurrences");
let balanced=0,trans=0,cuts=0;
for(let n=1;n<=13;++n) for(let w=0;3*Math.floor(w/3)<=n+0;++w) {
  const t=Math.floor(w/3), lens=Array(t).fill(3);
  for(let q=n-3*t;q>0;q-=2) lens.push(Math.min(q,2));
  const sides=lens.map((b,i)=>[b,lens.slice(0,i).reduce((x,y)=>x+y,0)]);
  assert.equal(lens.length,Math.ceil((n-Math.floor(w/3))/2));
  assert(lens.length*6>=3*n-w);
  assert(t*3<=w);
  ++balanced;
  for(let x=0;x<1<<n;++x){
    ++cuts;
    let live=0;
    for(const [b,j] of sides) {
      const c=(x>>j)&((1<<b)-1);
      live|=c<<j;
      for(let i=0;i<b;++i) if(c>>i&1) {
        const next=c^(1<<i);
        assert((next&c)===next&&pc(next)===pc(c)-1);
        ++trans;
      }
    }
    assert.equal(live,x);
  }
}
console.log("block attainments",balanced,"n/w pairs;",cuts,"live sets;",trans,"retirements");
// Independent saturated K4 hierarchy control. Leaves are the six exact
// pair roots. Internal capabilities are literal unions. Enumerate each
// unordered full binary tree on these distinct six leaves. Multifurcations
// can only expose fewer capabilities than their binary refinements.
const pairCaps=[3,5,9,6,10,12], memo=new Map();
function trees(x) {
  if(memo.has(x))return memo.get(x);
  const val=pairCaps.reduce((a,b,i)=>a|(x>>i&1?b:0),0);
  let out=[];
  if(pc(x)===1)out=[val===0?0:1<<val];
  else for(let a=(x-1)&x;a;a=(a-1)&x) if((a&(x&-x))!==0) {
    for(const l of trees(a))for(const r of trees(x^a))out.push(l|r|(1<<val));
  }
  memo.set(x,out);return out;
}
const ms=trees(63), tripleMarks=[7,11,13,14].reduce((x,y)=>x|(1<<y),0);
assert.equal(ms.length,945);
const maxK4=Math.max(...ms.map(x=>pc(x&tripleMarks)));
assert.equal(maxK4,3);
let endpoint=0;
for(let n=12;n<=1200;n+=3) {
  const w=n+12, s=n/3-1;
  assert.equal(12*s,5*n-w);
  assert.equal(Math.ceil((5*n-(w-1))/12),s+1);
  ++endpoint;
}
console.log("saturated K4",ms.length,"labelled binary forests refined to trees; at most",maxK4,"of 4 triples;",endpoint,"endpoint arithmetic cases");
