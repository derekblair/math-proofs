"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let z=0;for(;x;x&=x-1)++z;return z};
function gf(k){
  const q=1<<k, poly=[0,3,7,11,19,37,67,131,283][k];
  function mul(a,b){
    let r=0;
    for(;b;b>>=1) {
      if(b&1)r^=a;
      a<<=1;
      if(a&q)a^=poly;
    }
    return r;
  }
  const inv=Array(q).fill(0);
  for(let a=1;a<q;++a){
    const b=Array.from({length:q},(_,i)=>i).find(i=>mul(a,i)===1);
    assert(b>=1);inv[a]=b;
  }
  return {q,mul,inv};
}
function rank(rows,F){
  const A=rows.map(r=>r.slice());
  if(!A.length)return 0;
  let r=0;
  for(let j=0;j<A[0].length;++j) {
    let k=r;while(k<A.length&&!A[k][j])++k;
    if(k===A.length)continue;
    [A[r],A[k]]=[A[k],A[r]];
    const u=F.inv[A[r][j]];
    A[r]=A[r].map(x=>F.mul(x,u));
    for(let i=r+1;i<A.length;++i){
      const z=A[i][j]; A[i]=A[i].map((x,s)=>x^F.mul(z,A[r][s]));
    }
    ++r;
  }
  return r;
}
function stripe(n,F,H,O){
  const out=[];
  for(let i=0;i<n;++i)if(O>>i&1) {
    const row=Array.from({length:n},(_,j)=>
      j===i?1:(H>>j&1)?(pc(H)===1?1:F.inv[i^j]):0);
    assert.equal(row.filter(Boolean).length,pc(H)+1);
    out.push(row);
  }
  return out;
}
function survive(rows,n,C){return rows.map(row=>row.filter((_,j)=>!(C>>j&1)));}
let cases=0,partial=0,zero=0,binary=0;
for(let n=2;n<=8;++n) {
  const F=gf(Math.ceil(Math.log2(n))), full=(1<<n)-1;
  for(let H=0;H<full;++H) {
    const R=full^H,f=pc(H);
    for(let O=R;O;O=(O-1)&R) {
      const rows=stripe(n,F,H,O);
      for(let C=0;C<=full;++C) {
        if(pc(C)>f)continue;
        assert.equal(rank(survive(rows,n,C),F),pc(O));
        ++cases;if(O!==R)++partial;
      }
    }
    // Sharp failure at one more lane: capture all mandatory
    // contributors of a selected owner.
    const Q=R&-R, rows=stripe(n,F,H,Q);
    assert.equal(rank(survive(rows,n,H|Q),F),0);++zero;
  }
  // For f=1 the policy works even with unit binary coefficients.
  const F2=gf(1);
  for(let h=0;h<n;++h) {
    const H=1<<h,rows=stripe(n,F2,H,full^H);
    for(let c=0;c<n;++c){assert.equal(rank(survive(rows,n,1<<c),F2),n-1);++binary}
  }
}
console.log("complete/partial stripe survival",cases,"cases",partial,"partial;",zero,"sharp extra-lane failures;",binary,"binary single-hub rank controls");

// Literal all-other-open distributions on four lanes, two hubs.
// Condition on all captured cells and on the other visible key.
const F=gf(2), H=3, O=12, A=stripe(4,F,H,O);
let laws=0;
for(let C=0;C<16;++C)if(pc(C)<=2) {
  const buckets=new Map();
  for(let x=0;x<256;++x) {
    const vals=Array.from({length:4},(_,i)=>x>>(2*i)&3);
    const keys=A.map(r=>r.reduce((a,b,i)=>a^F.mul(b,vals[i]),0));
    const raw=vals.filter((_,i)=>C>>i&1);
    for(let test=0;test<keys.length;++test) {
      const id=JSON.stringify([test,raw,keys[test^1]]), y=keys[test];
      if(!buckets.has(id))buckets.set(id,Array(4).fill(0));
      ++buckets.get(id)[y];
    }
  }
  for(const v of buckets.values())assert(v.every(x=>x===v[0]));
  laws+=buckets.size;
}
console.log("literal captured-plus-all-other-open distributions",laws,"conditioned buckets");

// Check the full benchmark's arithmetic and per-lane rotation,
// including independent large-field rank checks on representative F.
const n=64,f=4,S=16,m=(n-f)*S,D=n*S, field=gf(6);
const owner=Array(n).fill(0), hub=owner.slice(), incident=owner.slice();
let sample=0;
const captures=[[],[0],[0,1,2,3],[0,4,8,12],[33,34,50,63],[59,60,61,62]];
for(let s=0;s<S;++s) {
  const hs=Array.from({length:4},(_,j)=>4*s+j), roots=Array.from({length:n},(_,i)=>i).filter(i=>!hs.includes(i));
  for(const i of roots) {++owner[i];++incident[i];}
  for(const h of hs){++hub[h];incident[h]+=roots.length;}
  const A=roots.map(i=>Array.from({length:n},(_,j)=>j===i?1:hs.includes(j)?field.inv[i^j]:0));
  for(const C of captures){
    assert.equal(rank(A.map(r=>r.filter((_,i)=>!C.includes(i))),field),n-f);
    ++sample;
  }
}
assert(owner.every(x=>x===15));assert(hub.every(x=>x===1));assert(incident.every(x=>x===75));
assert.equal(m,960);assert.equal(D,1024);assert.equal(D,m+f*Math.ceil(m/(n-f)));
assert.equal((f+1)*m,4800);assert.equal(f*m,3840);
assert.equal(m*D,983040);assert.equal(D*32,32768);assert.equal(n*32,2048);
assert.equal(n*1088,69632);assert.equal(n*(1088+1184),145408);
console.log("64-lane rotation validated,",sample,"large stripe ranks; 1024/4800 PRF calls and 75 incidences per lane");
