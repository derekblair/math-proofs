'use strict';
const A=require('node:assert/strict');
const pop=x=>x===0?0:1+pop(x&(x-1));
const sub=(a,b)=>(a&b)===a;
const tokens=Array.from({length:32},(_,i)=>i), T=tokens.filter(x=>pop(x)===3);
let patterns=0, incidence=0;
for(let mask=0;mask<1<<T.length;mask++){
  const C=T.filter((_,i)=>mask>>i&1);
  if(C.some((p,i)=>C.slice(i+1).some(q=>pop(p&q)>1))) continue;
  A.ok(C.length<=2);patterns++;
  for(const S of tokens){
    const z=pop(S), cop=C.filter(p=>sub(p,S)).length, non=T.filter(p=>!C.includes(p)&&sub(p,S)).length;
    A.ok(Math.max(0,z-2)<=cop+non);
    if(C.length===2) A.ok(Math.max(0,z-2)<=Number(cop===1)+non);
    incidence++;
  }
}
let seed=6774261n;
const rnd=k=>{seed=(2862933555777941757n*seed+3037000493n)&((1n<<64n)-1n);return Number((seed>>32n)%BigInt(k));};
const states=[0,0,0,0], checked={tupleCaps:0,pureFibers:0,rankTwoTraces:0};
const L=[3,12,48,192,768], K=1023;
const lift=S=>L.filter((_,i)=>S>>i&1).reduce((a,b)=>a|b,0);
const pair=tokens.filter(x=>pop(x)===2);
for(let trial=0;trial<15000;trial++){
  const m=trial%4, d=1+rnd(4), U=(1<<(10+d))-1;
  const expected=[[],[7],[7,28],[15]][m];
  const decl=[...expected,...pair.filter(p=>!expected.some(c=>sub(p,c)))].map(lift);
  const base=new Set([0,...L,...Array.from({length:10},(_,i)=>1<<i),...decl]);
  if(trial%9===0) base.add(U^K);
  for(const p of decl) if(rnd(3)===0) base.add(p|(rnd(1<<d)<<10));
  for(let j=0;j<3;j++){
    const mask=lift(T[rnd(T.length)])|(rnd(1<<d)<<10);
    if(mask!==U && rnd(2)!==0)base.add(mask);
    const extra=rnd(U+1);
    if(extra!==U && rnd(2)!==0)base.add(extra);
  }
  const G=new Set([0]);
  for(const x of base){for(const y of [...G])G.add(x&y);G.add(x);}
  const F=[...G].sort((a,b)=>pop(a)-pop(b));
  const rank=new Map();
  for(const x of F) rank.set(x,x===0?0:1+Math.max(...F.filter(y=>y!==x&&sub(y,x)).map(y=>rank.get(y))));
  if(Math.max(...rank.values())>5 || L.some(x=>rank.get(x)!==2)) continue;
  const closure=x=>{const c=F.filter(y=>sub(x,y));return c.length?c.reduce((a,b)=>a&b):null;};
  const p=pair.map(p=>closure(lift(p)));
  if(p.some(c=>c===null||rank.get(c)!==3))continue;
  const cluster=[...new Set(T.map(k=>closure(lift(k))).filter(c=>c!==null&&rank.get(c)===3))];
  if(cluster.length!==expected.length||cluster.some(c=>!expected.some(e=>lift(e)===c)))continue;
  states[m]++;
  for(const S of [...T,...tokens.filter(x=>pop(x)===4)]){
    const core=lift(S), c=closure(core);
    if(c===null||rank.get(c)<4)continue;
    A.ok(F.filter(x=>sub(core,x)).length<=d+6-pop(S));
    checked.tupleCaps++;
  }
  if(m<2)continue;
  const planes=m===2?cluster:[...new Set([...cluster,...p.filter((_,j)=>pair[j]&16)])];
  const M=planes.reduce((a,b)=>a|b,0), E=U^M, e=pop(E);
  const g=x=>planes.filter(p=>sub(p,x)).length;
  for(const p of planes) {
    const f=F.filter(x=>g(x)===1&&sub(p,x));
    for(const x of f)A.equal(x&M,p);
    for(let j=0;j<10+d;j++) if(E>>j&1) {
      A.ok(f.filter(x=>sub(1<<j,x)).length<=e);
      checked.pureFibers++;
    }
  }
  for(const w of F.filter(x=>rank.get(x)<=2&&sub(E,x))) {
    A.ok(new Set(F.map(x=>x&E)).size<=e+2);
    checked.rankTwoTraces++;
  }
}
A.ok(states.every(x=>x>30));
for(let i=0n;i<50000n;i++){
  const n=64000000n+i*i;
  A.ok(30n*n-3000n>29n*n && 29n*n-11400000n>28n*n);
  A.ok(n>2500n*400n);
  A.ok((150n-35n)*n-3n*170n*150n > (305n*n)/3n);
  A.ok(3n*(400n-110n)>805n);
  A.ok(30n*n+3000n+6800000n<194n*n+200n);
  A.ok(57n*n+400n+6800000n<97n*n+100n);
}
console.log(JSON.stringify({patterns,incidence,closedFamiliesByRegime:states,...checked,marginCases:50000}));
