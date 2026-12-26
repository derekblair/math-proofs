"use strict";
const assert = require("node:assert/strict");
function input(n, intervals, pred) {
  const r=intervals.length;
  if(typeof n!=="bigint"||n<0n||r>20||pred.length!==r) throw Error("invalid dimensions");
  const full=(1<<r)-1;
  for(let i=0;i<r;i++) {
    const [l,u]=intervals[i];
    if(typeof l!=="bigint"||typeof u!=="bigint"||l<0n||l>n+1n||u< -1n||u>n||
       !Number.isInteger(pred[i])||pred[i]<0||pred[i]>full||(pred[i]&(1<<i))) throw Error("invalid endpoint or predecessor");
  }
  return {r,full};
}
function blocks(n,intervals) {
  const cuts=new Set([0n,n+1n]);
  for(const [l,u] of intervals) if(l<=u) { cuts.add(l);cuts.add(u+1n); }
  const x=[...cuts].sort((a,b)=>a<b?-1:a>b?1:0),out=[];
  for(let i=0;i+1<x.length;i++) {
    let H=0;
    intervals.forEach(([l,u],j)=>{if(l<=x[i]&&x[i]<=u) H|=1<<j;});
    out.push([x[i+1]-x[i],H]);
  }
  return out;
}
function compressed(n,intervals,pred) {
  const {r,full}=input(n,intervals,pred),B=blocks(n,intervals);
  let f=Array(full+1).fill(0n),edges=0,powers=0;
  f[0]=1n;
  for(const [L,H] of B) {
    if(!H) continue;
    let g=f,out=f.slice(),coef=1n;
    for(let d=1;d<=r;d++) {
      const h=Array(full+1).fill(0n);
      let nonempty=false;
      for(let I=0;I<=full;I++) if(g[I]!==0n) {
        for(let m=H&~I;m;m&=m-1) {
          const bit=m&-m,j=31-Math.clz32(bit);
          if((I&pred[j])!==pred[j]) continue;
          h[I|bit]+=g[I];edges++;nonempty=true;
        }
      }
      if(!nonempty)break;
      coef=coef*(L+BigInt(d-1))/BigInt(d);powers++;
      for(let J=0;J<=full;J++) if(h[J]!==0n)out[J]+=coef*h[J];
      g=h;
    }
    f=out;
  }
  return {count:f[full],blocks:B.length,edges,powers};
}
function explicit(n,intervals,pred) {
  const {r,full}=input(n,intervals,pred);
  if(n>200000n) throw Error("literal replay cap");
  const f=Array(full+1).fill(0n);
  let edges=0;
  f[0]=1n;
  for(let a=0n;a<=n;a++)for(let I=0;I<=full;I++)if(f[I]!==0n)
    for(let j=0;j<r;j++) {
      const bit=1<<j,[l,u]=intervals[j];
      if(!(I&bit)&&(I&pred[j])===pred[j]&&l<=a&&a<=u){f[I|bit]+=f[I];edges++;}
    }
  return {count:f[full],edges};
}
function chainBeforeNumerator(n,intervals,pred,j,a) {
  if(a<1n||a>n||!Number.isInteger(j)||j<0||j>=pred.length)throw Error("invalid chain/outsider query");
  const v=intervals.slice(),[l,u]=v[j]; v[j]=[l,u<a?u:a-1n];
  return compressed(n,v,pred).count;
}
function outsiderBeforeNumerator(n,intervals,pred,i,j) {
  if(!Number.isInteger(i)||!Number.isInteger(j)||i===j||i<0||j<0||i>=pred.length||j>=pred.length)throw Error("invalid outsider query");
  const p=pred.slice();p[j]|=1<<i;
  return compressed(n,intervals,p).count;
}
function choose(n,k) {let c=1n;for(let d=1;d<=k;d++)c=c*(n-BigInt(d-1))/BigInt(d);return c;}
function replay() {
  let seed=20261208,checks=0,zero=0;
  const rnd=m=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0,(seed>>>8)%m);
  for(let test=0;test<1600;test++){
    const r=rnd(10),n=BigInt(rnd(40)),p=[],a=[];
    for(let j=0;j<r;j++) {
      let mask=0;for(let i=0;i<j;i++)if(rnd(4)===0)mask|=(1<<i);
      p.push(mask);
      const x=BigInt(rnd(Number(n)+1)),y=BigInt(rnd(Number(n)+1));
      a.push(x<=y?[x,y]:[y,x]);
    }
    const v=compressed(n,a,p),w=explicit(n,a,p);
    assert.equal(v.count,w.count);assert(v.blocks<=2*r+1);checks++;if(!v.count)zero++;
    if(r>0&&n>0n) {
      const j=rnd(r),t=BigInt(1+rnd(Number(n))),b=a.slice(),[l,u]=b[j];
      b[j]=[l,u<t?u:t-1n];
      assert.equal(chainBeforeNumerator(n,a,p,j,t),explicit(n,b,p).count);checks++;
    }
    if(r>1) {
      const i=rnd(r),j=(i+1+rnd(r-1))%r;
      assert.equal(outsiderBeforeNumerator(n,a,p,i,j)+outsiderBeforeNumerator(n,a,p,j,i),w.count);checks++;
    }
  }
  const pred=[0,0,1,1,2,4,3,6];
  const n=10n**30n,a=pred.map(()=>[0n,n]);
  const x=compressed(n,a,pred);
  const eQ=explicit(0n,pred.map(()=>[0n,0n]),pred).count;
  assert.equal(x.count,eQ*choose(n+BigInt(pred.length),pred.length));
  const m=10000n,b=pred.map((_,i)=>[BigInt(i*200),m-BigInt(i*250)]);
  const u=compressed(m,b,pred),v=explicit(m,b,pred);
  assert.equal(u.count,v.count);
  console.log(JSON.stringify({checks,zero,hugeChain:n.toString(),hugeBlocks:x.blocks,hugeCountDigits:x.count.toString().length,
    referenceExample:{n:String(m),r:pred.length,count:u.count.toString(),blocks:u.blocks,compressedEdgeAdds:u.edges,explicitEdgeAdds:v.edges}}));
}
if(require.main===module) replay();
module.exports={compressed,explicit,chainBeforeNumerator,outsiderBeforeNumerator};
