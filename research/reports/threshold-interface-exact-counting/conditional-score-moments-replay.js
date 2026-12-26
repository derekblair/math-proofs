"use strict";
const assert = require("node:assert/strict");
const range = n => Array.from({length:n},(_,i)=>i);
const size = x => 1<<x;
const power = (x,i) => x**BigInt(i);
function choose(n,k) {
  let x=1n;
  for(let i=1;i<=k && k<=n;i++) x=x*BigInt(n-i+1)/BigInt(i);
  return k<0||k>n ? 0n : x;
}
function chkMinor(mat) {
  // Exact fraction-free elimination, allowing singular input.
  const a=mat.map(row=>row.slice());
  let prev=1n;
  for(let c=0;c<a.length-1;c++){
    const p=a.findIndex((r,i)=>i>=c&&r[c]!==0n);
    if(p<0) return 0n;
    [a[p],a[c]]=[a[c],a[p]];
    for(let i=c+1;i<a.length;i++){
      for(let j=c+1;j<a.length;j++) {
        const z=a[c][c]*a[i][j]-a[i][c]*a[c][j];
        assert.equal(z%prev,0n);
        a[i][j]=z/prev;
      }
      a[i][c]=0n;
    }
    prev=a[c][c];
  }
  return a.at(-1).at(-1);  // Only zero/nonzero is used.
}
function testedSupport(mom,cap) {
  if(mom[0]===0n) return 0;
  for(let t=1;t<=cap;t++)
    if(chkMinor(range(t+1).map(i=>range(t+1).map(j=>mom[i+j])))===0n) return t;
  return cap+1;
}
function polyMul(a,b) {
  const out=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{out[i+j]+=x*y;}));
  return out;
}
function expand(p,weights) {
  const out=new Map();
  for(const [s,v] of p) weights.forEach((w,i)=>{
    const t=s|(1<<i);
    out.set(t,(out.get(t)??0n)+v*w);
  });
  return out;
}
function dot(xs,a) {
  return xs.reduce((z,x,i)=>z+x*((a>>i)&1),0);
}
function scan(rows,gates,lo,hi,p,k) {
  const qm=gates.map(g=>g.q), rm=gates.map(g=>g.r);
  const polys=[];
  for(let i=0,pq=new Map([[0,1n]]);i<=p-1;i++,pq=expand(pq,qm)){
    const row=[];
    for(let j=0,pr=pq;j<=2*k;j++,pr=expand(pr,rm)) row.push(pr);
    polys.push(row);
  }
  const out={rows:0,fibers:0,mixedOracles:0,small:0,big:0,skip:0,rejectedCoarse:0};
  for(const [x,b] of rows){
    out.rows++;
    const mask=range(size(b)).map(y=>gates.reduce((s,g,j)=>
      s|(+(dot(g.l,x)+dot(g.t,y)>=g.h)<<j),0));
    const qr=mask.map(m=>gates.reduce(([q,r],g,j)=>
      ((m>>j)&1)?[q+g.q,r+g.r]:[q,r],[0n,0n]));
    const support=[...new Set(qr.map(([q])=>q))];
    if(support.length>p){out.rejectedCoarse++;continue;}
    const counts=range(size(gates.length)).map(s=>BigInt(mask.filter(m=>(s&m)===s).length));
    const moments=polys.map(row=>row.map(pr=>{
      out.mixedOracles++;
      return [...pr.entries()].reduce((z,[s,w])=>z+w*counts[s],0n);
    }));
    for(const q of support){
      const cut=BigInt(lo)-BigInt(hi)*q;
      const rs=qr.filter(([s])=>s===q).map(([,r])=>r);
      const minR=rm.reduce((s,r)=>s+(r<0n?r:0n),0n), maxR=rm.reduce((s,r)=>s+(r>0n?r:0n),0n);
      if(cut<=minR||cut>maxR){out.skip++;continue;}
      const other=support.filter(s=>s!==q);
      const coeff=other.reduce((a,t)=>polyMul(a,[-t,1n]),[1n]);
      const denom=other.reduce((z,t)=>z*(q-t),1n);
      const got=range(2*k+1).map(j=>{
        const top=coeff.reduce((s,c,i)=>s+c*moments[i][j],0n);
        assert.equal(top%denom,0n);
        const ans=top/denom;
        assert.equal(ans,rs.reduce((s,r)=>s+power(r,j),0n));
        return ans;
      });
      const count=testedSupport(got,k);
      assert.equal(count,Math.min(k+1,new Set(rs).size));
      out.fibers++;
      if(count<=k)out.small++;else out.big++;
    }
  }
  return out;
}
let seed=0x94a64d6b;
const rand=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%k;};
const total={};
for(let t=0;t<360;t++){
  const a=1+rand(4), b=1+rand(4), m=1+rand(8), p=1+rand(6), k=1+rand(5);
  const g=range(m).map(()=>({
    l:range(a).map(()=>rand(9)-4), t:range(b).map(()=>rand(9)-4),
    h:rand(13)-6,q:BigInt(rand(5)-2),r:BigInt(rand(11)-5)*
      (t<320?1n:(1n<<137n)+BigInt(rand(1024)))
  }));
  const batch=scan(range(size(a)).map(x=>[x,b]),g,rand(25)-12,rand(14)+1,p,k);
  for(const [s,v] of Object.entries(batch)) total[s]=(total[s]??0)+v;
}
function supportParity(d,z) {
  const a=new Map();
  for(let w=0;w<d;w++) {
    const signedTests=range(w+z).reduce((s,i)=>s+(i%2?-1:1),0);
    const r=w+signedTests;
    a.set(r,(a.get(r)??0n)+choose(d-1,w));
  }
  assert.deepEqual([...a.entries()].sort((l,r)=>l[0]-r[0]),
    range(d+1).filter(w=>(w&1)===z).map(w=>[w,choose(d,w)]));
  return a;
}
let sharpPairs=0,sharpMomentComparisons=0,tailChecks=0;
for(let d=1;d<=12;d++)for(let e=1;e<=14;e++){
  const tx=[0,1].map(z=>supportParity(d,z)), ty=[0,1].map(z=>supportParity(e,z));
  const test=(f,match)=>[0,1].reduce((acc,z)=>acc+
    [...tx[z]].reduce((s,[x,w])=>s+
      [...ty[match?z:1-z]].reduce((t,[y,v])=>t+w*v*f(x,y),0n),0n),0n);
  for(let i=0;i<d+e;i++)for(let j=0;i+j<d+e;j++){
    const term=(x,y)=>power(BigInt(x),i)*power(BigInt(y),j);
    assert.equal(test(term,true),test(term,false));sharpMomentComparisons++;
  }
  for(let q=0;q<=d;q++)for(let h=1;h<=e;h++){
    const threshold=q*(e+1)+h;
    const tail=(x,y)=>BigInt(x*(e+1)+y>=threshold);
    assert.equal(test(tail,true)-test(tail,false),
      ((q+h)%2?-1n:1n)*choose(d,q)*choose(e-1,h-1));
    tailChecks++;
  }
  sharpPairs++;
}
console.log(JSON.stringify({total,sharpPairs,sharpMomentComparisons,tailChecks}));
