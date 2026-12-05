'use strict';
const A=require('node:assert/strict');
const pop=x=>x===0?0:1+pop(x&(x-1));
const sub=(a,b)=>(a&b)===a;
let randState=9182031n;
const rnd=k=>{randState=(2862933555777941757n*randState+3037000493n)&((1n<<64n)-1n);return Number((randState>>32n)%BigInt(k));};
const counter={denseNoTriple:0,coplanarTriple:0,pureFibers:0,exteriorTraces:0,tupleCapacity:0};
for(let z=0;z<22000;z++){
  const d=1+rnd(4), end=8+d, U=(1<<end)-1, C=255, E=U^C;
  const L=[3,12,48,192];
  const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  const triples=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]].map(T=>T.reduce((s,j)=>s|L[j],0));
  const declared=z%2===0?pairs.filter((_,j)=>j!==rnd(8)).map(([a,b])=>L[a]|L[b]):[triples[0],...L.slice(0,3).filter(()=>rnd(5)!==0).map(x=>x|L[3])];
  const gen=new Set([0,...L,...Array.from({length:8},(_,j)=>1<<j),...declared]);
  for(const x of declared) {
    for(let j=0;j<3;j++) gen.add(x|(rnd(1<<d)<<8));
  }
  for(let j=0;j<4;j++){
    const chosen=(z%2===0?triples:[triples[0],C]);
    const x=chosen[rnd(chosen.length)]|(rnd(1<<d)<<8);
    if(x!==U)gen.add(x);
  }
  for(let j=0;j<3;j++){const x=rnd(U+1);if(x!==U)gen.add(x);}
  if(z%3===0)gen.add(E);
  const G=new Set([0]);
  for(const x of gen){for(const y of [...G])G.add(x&y);G.add(x);}
  const F=[...G].sort((a,b)=>pop(a)-pop(b));
  const rank=new Map();
  for(const x of F)rank.set(x,x===0?0:1+Math.max(...F.filter(y=>y!==x&&sub(y,x)).map(y=>rank.get(y))));
  if(Math.max(...rank.values())>5||L.some(h=>rank.get(h)!==2))continue;
  const closure=x=>{
    const f=F.filter(y=>sub(x,y));
    return f.length?f.reduce((a,b)=>a&b):null;
  };
  const P=pairs.map(([a,b])=>closure(L[a]|L[b]));
  const plane=P.map(x=>x!==null&&rank.get(x)===3);
  const marked=x=>L.filter(h=>sub(h,x)).length;
  const z3=triples.map(closure);
  const c3=z3.filter(x=>x!==null&&rank.get(x)===3);
  if(c3.length===0&&L.every((_,i)=>pairs.filter((p,j)=>plane[j]&&p.includes(i)).length>=2)){
    counter.denseNoTriple++;
    for(const x of F.filter(y=>marked(y)>=2)) A.equal(x&C,L.filter(h=>sub(h,x)).reduce((a,b)=>a|b,0));
    for(const [a,b] of pairs){A.ok(F.filter(y=>marked(y)===2&&sub(L[a]|L[b],y)).length<=1+d*(d+1)/2);counter.tupleCapacity++;}
    for(const s of triples){A.ok(F.filter(y=>sub(s,y)).length<=d+2);counter.tupleCapacity++;}
  } else if(c3.length===1){
    counter.coplanarTriple++;
    const plist=[...new Set([c3[0],...P.filter((_,j)=>plane[j])])];
    const M=plist.reduce((a,b)=>a|b,0), E2=U^M, e=pop(E2);
    const g=x=>plist.filter(p=>sub(p,x)).length;
    for(const x of F) if(g(x)>=2)A.equal(marked(x),4);
    for(const p of plist){
      const f=F.filter(x=>g(x)===1&&sub(p,x));
      for(const x of f)A.equal(x&M,p);
      for(let j=0;j<end;j++)if(E2>>j&1){A.ok(f.filter(x=>sub(1<<j,x)).length<=e);counter.pureFibers++;}
    }
    for(const w of F.filter(x=>rank.get(x)<=2&&sub(E2,x))){
      A.ok(new Set(F.map(x=>x&E2)).size<=e+2);counter.exteriorTraces++;
    }
    if(plist.length===4){
      const R=F.filter(x=>marked(x)===0).length;
      const Sp=F.filter(x=>g(x)===1&&sub(c3[0],x)).length;
      const Sq=F.filter(x=>g(x)===1&&!sub(c3[0],x)).length;
      const J=F.filter(x=>g(x)===4).length;
      A.ok(J<=e+1);A.equal(F.reduce((a,x)=>a+marked(x),0),F.length-R+2*Sp+Sq+3*J);
    }
  }
}
A.ok(counter.denseNoTriple>50&&counter.coplanarTriple>100&&counter.exteriorTraces>10);
for(let j=0n;j<50000n;j++){
  const n=64000000n+j*j;
  A.ok(20n*n-3000n>19n*n && 19n*n-6550000n>18n*n);
  A.ok(n>3000n*1013n);
  // Dense branch: at t≥n²/100, 2t−104t/n exceeds the class cap.
  A.ok(20000n*n*n-10400n*n>10800n*n*n+660000n*n+22000000n);
  A.ok(128n*n+800n<188n*n+200n);
  A.ok(3n*(300n-67n)>600n+5n);
  A.ok(66n*n+300n+3120000n<94n*n+100n);
}
console.log(JSON.stringify({...counter,marginCases:50000}));
