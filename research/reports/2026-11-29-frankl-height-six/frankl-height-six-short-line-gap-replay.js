"use strict";
const assert=require("node:assert/strict");
const contains=(a,b)=>(a&b)===b;
function size(x){let c=0;for(;x;x&=x-1)c++;return c;}
const stats={families:0,thresholds:0,properTraceBounds:0,rankCaps:0,rankFourPackings:0,largeMemberCaps:0,planePairBudgets:0,momentChecks:0};
function run(n,family){
  const U=(1<<n)-1;
  assert(family.has(0)&&!family.has(U));
  const sets=[...family].sort((a,b)=>a-b),rank=new Map(),M=sets.length;
  for(const x of sets)for(const y of sets)assert(family.has(x&y));
  for(const x of sets){
    let r=0;
    for(const y of sets){if(y>=x)break;if(contains(x,y))r=Math.max(r,rank.get(y)+1);}
    assert(r<=5);rank.set(x,r);
  }
  const K=Math.max(2,...sets.filter(x=>rank.get(x)===2).map(size));
  const planes=sets.filter(x=>rank.get(x)===3);
  const container=(x)=>sets.filter(z=>contains(z,x)).length;
  const highRanks=sets.filter(x=>rank.get(x)>=4);
  for(const x of highRanks){
    assert(container(x)<=1+n-size(x));stats.rankCaps++;
    if(rank.get(x)!==4)continue;
    const extra=sets.filter(y=>y!==x&&contains(y,x)).map(y=>y^x);
    for(let i=0;i<extra.length;i++)for(let j=0;j<i;j++)assert((extra[i]&extra[j])===0);
    assert(extra.reduce((s,y)=>s+size(y),0)<=n-size(x));stats.rankFourPackings++;
    for(let min=1;min<=n-size(x);min++){
      assert(extra.filter(y=>size(y)>=min).length*min<=n-size(x));stats.largeMemberCaps++;
    }
  }
  for(let T=K+1;T<=Math.min(n,K+5);T++){
    const P=planes.filter(x=>size(x)>=T),m=P.length,W=U^P.reduce((x,p)=>x|p,0);
    let pairs=0,sizes=0,total=0,addPairs=0;
    for(let i=0;i<m;i++){
      const x=P[i];sizes+=size(x);
      for(let j=0;j<i;j++){
        const y=P[j],g=container(x|y);
        assert(size(x&y)<=K);
        assert(g<=n-size(x)-size(y)+K+1);
        addPairs+=g;stats.planePairBudgets++;
      }
    }
    for(const x of sets){
      const z=P.filter(p=>contains(x,p)).length;total+=z;pairs+=z*(z-1)/2;
      if(rank.get(x)<=3)assert(size(x&W)<=T);
    }
    assert.equal(pairs,addPairs);
    assert(pairs<=m*(m-1)/2*(n+K+1)-(m-1)*sizes);
    assert(2*M*pairs>=total*total-M*total);stats.momentChecks++;
    for(const x of highRanks){
      const h=size(x&W),g=container(x);
      let traceMax=0,mass=0;
      for(const y of sets){
        const s=size(x&y&W);mass+=s;
        if(!contains(y,x))traceMax=Math.max(traceMax,s);
      }
      assert(mass<=h*g+traceMax*(M-g));stats.properTraceBounds++;
    }
    stats.thresholds++;
  }
  stats.families++;
}
let seed=0x56d17731;
const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m;};
for(let z=0;z<1000;z++){
  const n=9+rnd(6),v=Array.from({length:n},(_,i)=>1<<i),g=new Set([0,...v]);
  if(z%4===0){
    // The large rank-three set is a Fano plane; many full traces survive into ranks four and five.
    for(const p of [127,7,25,97,42,82,76,52])g.add(p);
    for(let i=7;i<n;i++){
      if(rnd(4)>0)g.add(127|v[i]);
      for(let j=i+1;j<n;j++)if(rnd(4)>0 && (127|v[i]|v[j])!==(1<<n)-1)g.add(127|v[i]|v[j]);
    }
  }else{
    for(let j=0;j<38;j++){
      const k=2+rnd(4);let x=0;
      while(size(x)<k)x|=v[rnd(n)];
      g.add(x);
    }
  }
  for(const x of g)for(const y of g)g.add(x&y);
  run(n,g);
}
assert(stats.properTraceBounds>0&&stats.planePairBudgets>0);
console.log(stats);
