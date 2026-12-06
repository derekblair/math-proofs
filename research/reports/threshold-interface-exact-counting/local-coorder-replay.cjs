'use strict';
const assert = require('node:assert/strict');
let seed=0x829d0113;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
const max=(a,b)=>a>b?a:b, abs=a=>a<0n?-a:a;
function signed(weights,k,visit,i=0,s=0){
  visit(s);
  if(k===0)return;
  for(let j=i;j<weights.length;j++){
    signed(weights,k-1,visit,j+1,s+weights[j]);
    signed(weights,k-1,visit,j+1,s-weights[j]);
  }
}
function keyWeights(n,k){
  const w=[];
  for(let i=0;i<n;i++){
    const forb=new Set();
    signed(w,k-1,s=>forb.add(Math.abs(s)));
    let z=1; while(forb.has(z))z++;
    w.push(z);
  }
  return w.map(BigInt);
}
function dot(w,x){return w.reduce((s,a,i)=>s+((x>>>i)&1?a:0n),0n);}
const id=(n)=>Array.from({length:2**n},(_,i)=>i);
const pop=(a)=>{let b=0; for(;a;a&=a-1)b++;return b;};
const flag=(s,t)=>s>=t?1n:0n;
let saturated=0, local=0, gates=0, direct=0, solutions=0, global=0, fibers=0;
function lower(A,t,f){
  let l=0,r=A.length;
  while(l<r){let m=(l+r)>>>1;if(f(A[m])<t)l=m+1;else r=m;}
  return l;
}
const ord=(a,b)=>a<b?-1:a>b?1:0;
function globalCount(n,w,G,u,theta){
  const z=n>>>1, X=id(z), Y=id(n-z).map(y=>y<<z);
  const wy=Y.map(y=>dot(w,y)).sort(ord);
  const wx=X.map(x=>dot(w,x));
  let raw=0n;
  const events=new Map();
  for(let j=0;j<G.length;j++){
    const {a,t}=G[j];
    const B=Y.map(y=>[dot(a,y),dot(w,y)]).sort((p,q)=>ord(p[0],q[0]));
    const suff=Array(B.length);
    for(let i=B.length-1;i>=0;i--)suff[i]=i===B.length-1||B[i][1]<suff[i+1]?B[i][1]:suff[i+1];
    let cut=null;
    for(let i=0;i<X.length;i++){
      const h=lower(B,t-dot(a,X[i]),v=>v[0]);
      if(h<B.length){
        const v=wx[i]+suff[h];
        if(cut===null||v<cut)cut=v;
      }
    }
    if(cut!==null)events.set(cut,(events.get(cut)||0n)+u[j]);
  }
  let out=0;
  const keys=[...events.keys()].sort(ord);
  function floor(t){return t===null?2**n:wx.reduce((acc,a)=>acc+lower(wy,t-a,v=>v),0);}
  let prev=0;
  for(const c of keys){
    const next=floor(c);
    if(raw>=theta)out+=next-prev;
    prev=next;raw+=events.get(c);
  }
  if(raw>=theta)out+=2**n-prev;
  return out;
}
for(let z=0;z<180;z++){
  const n=3+rng(7), k=1+rng(n), Q=id(n), m=1+rng(7);
  const huge=BigInt(1)<<BigInt(rng(84));
  const draw=r=>BigInt(rng(2*r+1)-r);
  const W=keyWeights(n,k), keys=Q.map(x=>dot(W,x)), R=W.reduce((s,a)=>s+a,0n);
  const orig=Array.from({length:m},()=>({a:Array.from({length:n},()=>draw(33)*huge+draw(33)),t:draw(45)*huge+draw(45)}));
  const top=Array.from({length:m},()=>draw(8)), theta=draw(22);
  const scale=orig.reduce((b,g)=>max(b,max(abs(g.t),g.a.reduce((s,a)=>s+abs(a),0n))),0n)*2n+1n;
  const shifted=orig.map(({a,t})=>({a:a.map((bi,i)=>bi+scale*W[i]),t}));
  const lift=shifted.map(g=>Q.map(x=>dot(g.a,x)));
  const original=orig.map(g=>Q.map(x=>dot(g.a,x)));
  const boost=1n+top.reduce((s,a)=>s+abs(a),abs(theta));
  const expect=Q.map(x=>flag(top.reduce((s,u,j)=>s+u*flag(original[j][x],orig[j].t),0n),theta));
  for(const x of Q) for(let y=x+1;y<Q.length;y++)if(pop(x^y)<=k){
    assert(keys[x]!==keys[y]);local++;
    for(const a of lift){assert.equal(ord(a[x],a[y]),ord(keys[x],keys[y]));gates++;}
  }
  // Evaluate every assignment in every slice in the small cases, including empty keys.
  // For larger cases query every occupied slice and include extreme unoccupied keys.
  const sliceKeys=n<=6&&R<=1200n?Array.from({length:Number(R)+1},(_,i)=>BigInt(i)):[-1n,...new Set(keys),R+1n];
  let observed=0n;
  for(const s of sliceKeys){
    fibers++;
    for(const x of Q){
      const U=top.reduce((a,u,j)=>{
        const h=flag(lift[j][x],orig[j].t+scale*s);
        if(keys[x]!==s){assert.equal(h,flag(keys[x],s));saturated++;}
        return a+u*h;
      },0n);
      const got=flag(U+boost*flag(keys[x],s)-boost*flag(keys[x],s+1n),theta+boost);
      assert.equal(got,keys[x]===s?expect[x]:0n); observed+=got;direct++;
    }
  }
  assert.equal(observed,expect.reduce((a,b)=>a+b,0n));solutions+=Number(observed);
  // Independent global algorithm: scores may differ by gate on ties and elsewhere.
  // Force each activation to depend on only the common key, not its numerical score.
  const H=orig.map(({a},j)=>({a:a.map((b,i)=>b+scale*W[i]),t:scale*BigInt(rng(Number(R)+3))-scale/2n}));
  const brute=Q.reduce((s,x)=>s+Number(flag(top.reduce((v,u,j)=>v+u*flag(dot(H[j].a,x),H[j].t),0n),theta)),0);
  // The randomized fixtures have a feasible monotone key boundary when all key ties agree.
  const ties=H.every(g=>{
    const groups=new Map();
    for(const x of Q){
      const key=keys[x], hit=flag(dot(g.a,x),g.t);
      if(groups.has(key)&&groups.get(key)!==hit)return false;
      groups.set(key,hit);
    }
    const sorted=[...groups].sort((a,b)=>ord(a[0],b[0]));
    return sorted.every((x,i)=>!i||sorted[i-1][1]<=x[1]);
  });
  if(ties){assert.equal(globalCount(n,W,H,top,theta),brute);global++;}
}
assert(global>=20);
console.log(JSON.stringify({circuits:180,local,gateOrders:gates,saturated,sliceEvaluations:direct,accepted:solutions,global,fibers}));
