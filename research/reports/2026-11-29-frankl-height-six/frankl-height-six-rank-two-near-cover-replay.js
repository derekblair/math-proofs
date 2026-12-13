"use strict";
const assert=require("node:assert/strict");
const size=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
const sub=(x,y)=>(x&y)===x;
const B=d=>1+d+d*(d-1)/2;
const q={families:0,crossPairs:0,rankThreeJoint:0,rankFourPlusJoint:0,noJoint:0,partialChecks:0,singleExteriorChecks:0,residualIncidences:0};
function check(n,H1,H2,g){
  const U=(1<<n)-1,T=H1|H2,d=n-size(T),S=[...g].sort((a,b)=>a-b);
  assert(g.has(0)&&!g.has(U));
  const rank=new Map();
  for(const x of S){
    let r=0;
    for(const y of S){if(y>=x)break;if(sub(y,x))r=Math.max(r,1+rank.get(y));}
    if(r>5)return;
    rank.set(x,r);
  }
  assert.equal(rank.get(H1),2);assert.equal(rank.get(H2),2);
  const both=S.filter(a=>sub(T,a)),R=S.filter(a=>!sub(H1,a)&&!sub(H2,a));
  const rankJ=both.length?rank.get(both.reduce((a,b)=>a&b)):0;
  if(!rankJ)q.noJoint++;
  else if(rankJ===3)q.rankThreeJoint++;
  else {assert(rankJ>=4);q.rankFourPlusJoint++;assert(both.length<=d+1);}
  assert(both.length<=B(d));
  const V=Array.from({length:n},(_,i)=>1<<i),L=V.filter(a=>H1&a&&!(H2&a)),M=V.filter(a=>H2&a&&!(H1&a));
  for(const H of [H1,H2]){
    for(const y of V.filter(v=>!(H&v))){
      const a=S.filter(X=>sub(H|y,X));assert(a.length<=B(n-size(H)-1));
      const remainder=S.filter(X=>!sub(H,X)&&sub(y,X));
      const pairs=V.filter(v=>H&v).reduce((u,v)=>u+remainder.filter(X=>sub(v,X)).length,0);
      assert(pairs<=remainder.length);q.singleExteriorChecks++;
    }
  }
  let incidence=0;
  for(const x of L)for(const y of M){
    const A=S.filter(a=>sub(H1|y,a)&&!sub(H2,a)),D=S.filter(a=>sub(H2|x,a)&&!sub(H1,a));
    for(const a of A){assert.equal(a&H2,y);assert(rank.get(a)>=3);}
    for(const a of D){assert.equal(a&H1,x);assert(rank.get(a)>=3);}
    assert(A.length<=B(d)&&D.length<=B(d));
    if(rankJ===3)assert(A.length+D.length===0);
    const r=R.filter(a=>sub(x|y,a)).length;incidence+=r;
    const total=S.filter(a=>sub(x|y,a)).length;
    assert.equal(total-r,both.length+A.length+D.length);
    assert(total-r<=2*B(d)+d+1);q.crossPairs++;q.partialChecks+=2;
  }
  assert(incidence<=R.length);
  q.residualIncidences+=incidence;q.families++;
}
let seed=0x7b432eb;
const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;};
for(let z=0;z<780;z++){
  const k1=3+rnd(4),k2=3+rnd(4),over=z%5===0?1:0,d=1+rnd(3),n=k1+k2-over+d,U=(1<<n)-1;
  const H1=(1<<k1)-1,H2=((1<<k2)-1)<<(k1-over),T=H1|H2,ext=U^T;
  const V=Array.from({length:n},(_,i)=>1<<i),L=V.filter(a=>H1&a&&!(H2&a)),M=V.filter(a=>H2&a&&!(H1&a));
  const g=new Set([0,...V,H1,H2]);
  for(let i=0;i<20;i++){
    const x=L[rnd(L.length)],y=M[rnd(M.length)],a=ext&rnd(1<<n);
    const g0=z%3;
    let p=x|y|a;
    if(g0!==0&&rnd(3)===0)p=T|a;
    else if(!over&&g0!==1&&rnd(3)===0)p=(rnd(2)?H1|y:H2|x)|a;
    if(p!==U)g.add(p);
  }
  for(const a of g)for(const b of g)g.add(a&b);
  check(n,H1,H2,g);
}
assert(q.rankThreeJoint>0&&q.rankFourPlusJoint>0&&q.noJoint>0);
console.log(q);
