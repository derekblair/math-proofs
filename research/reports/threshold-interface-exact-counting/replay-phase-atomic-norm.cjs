'use strict';
const assert = require('node:assert/strict');
// z = exp(pi*i/q), q dyadic. Z[z]/(z^q+1) represents exact numerators.
let patterns=0, atoms=0, moments=0, tilt=0;
for (const [q,max] of [[4,6],[8,4],[16,3]]) {
  const root = k => {
    k = (k%(2*q)+2*q)%(2*q);
    const a=Array(q).fill(0n); a[k%q]=k<q?1n:-1n; return a;
  };
  const unit=root(0), zero=()=>Array(q).fill(0n);
  const add=(a,b)=>a.map((x,j)=>x+b[j]);
  const sub=(a,b)=>a.map((x,j)=>x-b[j]);
  const mul=(a,b)=> {
    const z=zero();
    for(let i=0;i<q;i++) if(a[i]) for(let j=0;j<q;j++) if(b[j]) z[(i+j)%q] += (i+j<q?1n:-1n)*a[i]*b[j];
    return z;
  };
  const conj=a=>a.map((_,i)=>i===0?a[0]:-a[q-i]);
  const tw=a=>add(a,conj(a));
  const pow=(a,k)=>{let r=unit;while(k--) r=mul(r,a);return r;};
  const population=(b,m)=>Array.from({length:m},(_,j)=>(b>>j)&1).reduce((s,x)=>s+x,0);
  const real=a=>a.reduce((s,x,j)=>s+Number(x)*Math.cos(Math.PI*j/q),0);
  for(let m=1;m<=max;m++){
    const N=1<<m, basis=Array.from({length:N},(_,b)=>population(b,m));
    const d=pow(add(unit,root(1)),m);
    for(let b=0;b<N;b++){
      let s=zero();
      for(let j=0;j<N;j++) s=add(s,root(m-basis[j]+2*basis[j&b]));
      assert.deepEqual(s,mul(d,root(basis[b])));patterns++;
    }
    const meanNum=pow(add(unit,root(1)),m), f2Num=pow(add(unit,root(2)),m);
    const conjugateSym=(a)=>mul(a,conj(a));
    const rho=Math.cos(Math.PI/(2*q)), bound=rho**m;
    for(let k=0;k<q**m;k++){
      let j=k;const p=Array.from({length:m},()=>{const a=j%q;j=(j-a)/q;return 2*a;});
      let s=zero(), plus=zero(), minus=zero(), shift=zero(), directCov=zero();
      for(let b=0;b<N;b++){
        const phase=p.reduce((h,a,i)=>h+((b>>i)&1)*a,0);
        s=add(s,root(phase)); plus=add(plus,root(phase+basis[b])); minus=add(minus,root(phase-basis[b]));
        directCov=add(directCov,mul(root(phase),sub(tw(root(basis[b])).map(z=>z*BigInt(N)),tw(meanNum))));
      }
      for(const [literal,t] of [[s,0],[plus,1],[minus,-1]]) {
        const fact=p.reduce((v,a)=>mul(v,add(unit,root(a+t))),unit);
        assert.deepEqual(literal,fact);moments++;
        if(t) {
          shift=add(shift,fact);
          assert(real(conjugateSym(fact))<=N*N*bound*bound+1e-7);
        }
      }
      assert.deepEqual(directCov,sub(shift.map(z=>z*BigInt(N)),mul(tw(meanNum),s)));
      assert(real(conjugateSym(directCov))<= (4*N*N*bound)**2+0.01);
      atoms++;
    }
    const fourVar= add(root(0).map(z=>z*2n*BigInt(N*N)),
      sub(tw(f2Num).map(z=>z*BigInt(N)),mul(tw(meanNum),tw(meanNum))));
    const tiltDirect=basis.reduce((v,b)=>add(v,pow(sub(tw(root(b)).map(z=>z*BigInt(N)),tw(meanNum)),2)),zero());
    assert.deepEqual(tiltDirect,fourVar.map(z=>z*BigInt(N)));
    assert(real(fourVar)/(4*N*N)>=0.5-1.5*bound*bound-1e-8); tilt++;
  }
}
console.log({patterns,atoms,moments,tilt});
