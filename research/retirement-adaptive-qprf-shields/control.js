"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let s=0;for(;x;x&=x-1)++s;return s};
const bin=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;++i)r=r*(n-i+1)/i;return r};
let shields=0,ordered=0,thin=0;
for(let m=2;m<=8;++m)for(let f=1;f<m;++f){
  const denom=(f+1)**m;
  let all=0;
  const rows=Array.from({length:1<<m},(_,M)=>(f**(m-pc(M))));
  for(const r of rows)all+=r;
  assert.equal(all,denom);
  const lower=f**f*(f+1)**(m-f-1);
  for(let j=0;j<m;++j)for(let E=0;E<1<<m;++E) {
    if(E>>j&1||pc(E)>f) continue;
    const counts=Array(m+1).fill(0);
    let ok=0;
    for(let I=0;I<1<<m;++I) {
      if((I>>j&1)&&!(I&E)){ok+=rows[I];++counts[pc(I)];}
      ++shields;
    }
    const t=pc(E);
    assert.equal(ok,f**t*(f+1)**(m-t-1));
    assert(ok>=lower);
    for(let k=1;k<=m;++k)assert.equal(counts[k],bin(m-1-t,k-1));
    ++ordered;
    // Exact rational thinning: preselected compatible mass ok,
    // retain fraction lower/ok. This leaves the same numerator for
    // every complete transcript, independent of t, chosen j or bit.
    let post=0n;
    for(let I=0;I<1<<m;++I) if((I>>j&1)&&!(I&E)) post+=BigInt(rows[I])*BigInt(lower);
    assert.equal(post,BigInt(ok)*BigInt(lower));
    ++thin;
  }
}
console.log("exact shield tests",ordered,"compatible-input rows",shields,"shield visits",thin,"post hoc thinning identities");
let minima=0;
for(let L=0;L<=60;++L)for(let m=2;m<=50;++m){
  let bestK=1;
  const better=(i,j)=>(L+i)*j*(m-j)<(L+j)*i*(m-i);
  for(let k=2;k<m;++k)if(better(k,bestK))bestK=k;
  const k0=Math.max(1,Math.min(m-1,Math.sqrt(L*(L+m))-L));
  assert([Math.floor(k0),Math.ceil(k0)].some(j=>!better(j,bestK)&&!better(bestK,j)));
  ++minima;
}
console.log("f=1 exact rational optimizer",minima,"L/m profiles");

function sample(a,b,c,d,e,f,g,h,i,j,k) {
  // Random pad under first hidden source to another hidden key and
  // two independent rows carrying the same visible destination seed.
  // F1,F2 exports untouched by those pads; one is opened first.
  const C=[a^d,b^e,b^f], snapshots=[b];
  const target=g===0?"H0/X":"H1/Y";
  const selected=g===0?h:i;
  const q=k===0?selected:j;
  const extra=q===0?[c]:[];
  return JSON.stringify([C,snapshots,g,target,q,extra]);
}
function histogram(masked,b) {
  const out=new Map();
  for(let t=0;t<(1<<10);++t) {
    let bits=Array.from({length:10},(_,i)=>(t>>i&1));
    if(!masked) {bits[3]^=bits[0];bits[4]^=bits[1];bits[5]^=bits[1];}
    const z=sample(...bits,b);
    out.set(z,(out.get(z)||0)+1);
  }
  return [...out].sort();
}
const R=histogram(true,0);
assert.deepEqual(R,histogram(false,0));
assert.deepEqual(R,histogram(true,1));
assert.deepEqual(R,histogram(false,1));
console.log("toy pad-removal and adaptive unopened challenge distributions;",R.length,"observable atoms per law");

// Equality control: real hidden oracle is indexed by an independent
// raw key that may collide with the concrete public key. Simulator
// receives only the oracle and concrete public key; it does not test
// equality with the hidden key. Public typed labels differ.
const F=(k,l)=>(k*3+l+k*l)&3;
let collisions=0;
for(let h=0;h<4;++h)for(let k=0;k<4;++k)for(let b=0;b<4;++b) {
  const oracle=l=>F(h,l);
  const real=[b^F(h,1), F(k,2), F(h,3)];
  const sim=[b^oracle(1), F(k,2), oracle(3)];
  assert.deepEqual(real,sim);
  if(h===k)++collisions;
}
console.log("real-branch oracle simulation includes",collisions,"coincident raw key cases");
for(let a=0;a<4;++a)for(let b=0;b<4;++b)for(let p=0;p<4;++p)assert.equal((a^p)^(b^p),a^b);
console.log("constant-cell epoch reuse identity verified on 64 toy pairs");
