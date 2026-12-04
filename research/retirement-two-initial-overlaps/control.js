"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let c=0;for(;x;x&=x-1)++c;return c};
const f=m=>m<2?0n:BigInt(m-2)*(2n**BigInt(m-1)-1n);
const B=(n,s)=>{const b=Math.floor(n/s),r=n%s;return BigInt(s-r)*f(b)+BigInt(r)*f(b+1)};
const bin=(n,k)=>{let x=1n;for(let i=1;i<=k;++i)x=x*BigInt(n-i+1)/BigInt(i);return x};
let seed=7024729;
const rnd=()=>(seed=(Math.imul(1664525,seed)+1013904223)>>>0);

function game(labels,es,priv,sh) {
  const m=labels.length, x=sh&-sh, y=sh^x, full=priv[0]|priv[1]|sh;
  const cap=Array(m).fill(0), reach=cap.slice();
  for(let i=m-1;i>=0;--i){
    cap[i]=pc(labels[i])===1?labels[i]:0;
    reach[i]=1<<i;
    for(const j of es[i]){cap[i]|=cap[j];reach[i]|=reach[j]}
  }
  assert.deepEqual(cap.slice(0,2),priv.map(v=>v|sh));
  const memo=[new Map(),new Map()];
  let ns=0,ms=0,paths=0;
  function L(i,weak) {
    const tab=memo[+weak];
    if(tab.has(i))return tab.get(i);
    let ok=true;
    for(let z=cap[i];z;z&=z-1){
      const q=cap[i]^(z&-z);
      if(!q||(weak&&q===sh))continue;
      let found=false;
      for(let j=0;j<m;++j)if((reach[i]>>j&1)&&cap[j]===q&&L(j,weak)){found=true;break;}
      if(!found){ok=false;break;}
    }
    tab.set(i,ok);++ms;return ok;
  }
  function good(i,X){
    return cap.some((value,k)=>(reach[i]>>k&1)&&value===(priv[i]|X)&&L(k,false));
  }
  const sc=Array.from({length:full+1},()=>[]);
  for(let i=0;i<m;++i) {
    sc[cap[i]].push(1<<i);
    for(let j=i+1;j<m;++j)sc[cap[i]|cap[j]].push((1<<i)|(1<<j));
  }
  const gm=new Map();
  function G(S,Q) {
    if(gm.has(S))return gm.get(S);
    let D=0;
    for(let z=S;z;z&=z-1)D|=reach[31-Math.clz32(z&-z)];
    let ok=true;
    for(let z=Q;z;z&=z-1){
      const q=Q^(z&-z);
      if(!q)continue;
      let found=false;
      for(const S1 of sc[q]) if((D&S1)===S1){++paths;if(G(S1,q)){found=true;break}}
      if(!found){ok=false;break}
    }
    gm.set(S,ok);++ns;return ok;
  }
  const g=G(3,full);
  const gx=[good(0,x),good(1,x)],gy=[good(0,y),good(1,y)];
  const fb=[good(0,sh),good(1,sh)];
  const mExists=gx[0]&&gy[1]||gx[1]&&gy[0];
  let wf=false;
  if(g){
    assert(gx[0]||gx[1]);assert(gy[0]||gy[1]);
    if(!mExists&&!fb.some(Boolean)){
      const h=gx[0]?0:1;
      assert.equal(gx[1-h],false);assert.equal(gy[1-h],false);
      assert(gy[h]);assert(L(h,true));wf=true;
    }
  }
  return {g,gx,gy,fb,wf,ns,ms,paths};
}
const fixture=[13,14,5,9,12,1,2,4,8], es=[[2,3],[4,6],[5,7],[5,8],[7,8],[],[],[],[]];
const F=game(fixture,es,[1,2],12);
assert.equal(F.g,true);assert.deepEqual(F.gx,[true,false]);assert.deepEqual(F.gy,[true,false]);
assert.deepEqual(F.fb,[false,false]);assert(F.wf);
console.log("actual positive Hall-failure relay fixture passes; no literal full-good owner");

let rows=0,win=0,hfail=0,global=0,local=0,trans=0;
for(const size of [1,2]) {
  const a=(1<<size)-1,b=a<<size,sh=3<<(2*size),priv=[a,b];
  const a0=a|sh,b0=b|sh;
  const labels=[a0,b0];
  for(let z=sh|a|b;z;--z)if(z!==a0&&z!==b0&&((a0&z)===z||(b0&z)===z))labels.push(z);
  for(let trial=0;trial<1600;++trial){
    const es=labels.map(()=>[]);
    for(let i=0;i<labels.length;++i)for(let j=i+1;j<labels.length;++j){
      if((labels[i]&labels[j])!==labels[j])continue;
      if(i<2&&pc(labels[j])===1 || (rnd()>>>22)%16<(trial%16+1))es[i].push(j);
    }
    const R=game(labels,es,priv,sh);
    ++rows;if(R.g)++win;if(R.wf)++hfail;global+=R.ns;local+=R.ms;trans+=R.paths;
  }
}
assert(win>0);
console.log(rows,"literal online games;",win,"global wins",hfail,"weak-only Hall branches;",global,local,trans,"global/local states and traversed possible moves");

let cuts=0,policies=0;
for(let p=1;p<=10;++p) {
  const m=p+2,sh=3<<p,F=(1<<m)-1;
  let nv=0,ne=0,reach=Array(F+1).fill(0);
  for(let u=1;u<=F;++u) {
    if(u===sh)continue;
    ++nv;
    if(pc(u)===1)reach[u]=u;
    for(let z=u;z;z&=z-1){
      const v=u^(z&-z);
      if(v&&v!==sh){++ne;reach[u]|=reach[v];}
    }
    assert.equal(reach[u],u);
    ++cuts;
  }
  assert.equal(BigInt(ne-nv+1),f(m)-BigInt(p+1));
  ++policies;
}
console.log(policies,"weak subset policies;",cuts,"literal singleton reachability checks");
let profiles=0, min12=1n<<100n;
for(let p=1;p<=8;++p)for(let q=1;q<10-p;++q){const r=10-p-q;const v=f(p+2)-BigInt(p+1)+f(q)+f(r)+bin(Math.min(q,r),Math.ceil(Math.min(q,r)/2));if(v<min12)min12=v;}
for(let s=2;s<=20;++s) for(let p=1;p<=15;++p) for(let q=1;q<=15;++q) {
  const others=[q,...Array.from({length:s-2},()=>q+((rnd()>>>17)%6))];
  const n=p+2+others.reduce((x,y)=>x+y,0);
  const L=f(p+2)-BigInt(p+1)+others.reduce((v,b)=>v+f(b),0n);
  if(s===3&&n===12&&min12>L+bin(q,Math.ceil(q/2)))min12=L+bin(q,Math.ceil(q/2));
  assert(L+bin(q,Math.ceil(q/2))>=B(n,s));++profiles;
}
assert.equal(min12,45n);
console.log(profiles,"profile inequalities; smallest exact n12/s3 weak-only lower",String(min12));
