"use strict";
const {strict: A}=require("node:assert");
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const subset=(x,y)=>(x&y)===x;
let families=0, lines=0, planes=0, traceChecks=0, overlaps=0;
for(let n=2;n<=4;n++){
  const U=(1<<n)-1, base=[0,...Array.from({length:n},(_,i)=>1<<i)];
  const free=Array.from({length:U},(_,i)=>i).filter(x=>pop(x)>=2);
  for(let j=0;j<(1<<free.length);j++){
    const C=[...base,...free.filter((_,i)=>(j>>i)&1)].sort((a,b)=>pop(a)-pop(b)||a-b), S=new Set(C);
    if(!C.every(x=>C.every(y=>S.has(x&y)))) continue;
    families++;
    const R=new Map([[0,0]]);
    for(const x of C.slice(1))R.set(x,1+Math.max(...C.filter(y=>y!==x&&subset(y,x)).map(y=>R.get(y))));
    const L=C.filter(x=>R.get(x)===2), P=C.filter(x=>R.get(x)===3);
    const closure=q=>{const Z=C.filter(x=>subset(q,x));return Z.length?Z.reduce((z,x)=>z&x,U):null;};
    lines+=L.length;planes+=P.length;
    for(const q of L){
      for(const x of C){A([0,q].includes(x&q)||pop(x&q)===1);traceChecks++;}
      for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const ab=(1<<a)|(1<<b);if(subset(ab,q))A.equal(closure(ab),q);}
    }
    for(const q of P){
      for(const x of C){A((x&q)===q||R.get(x&q)<=2);traceChecks++;}
      for(const x of P)if(q<x){A(R.get(q&x)<=2);const Uq=closure(q|x);A(Uq===null||R.get(Uq)>=4);overlaps++;}
    }
  }
}
console.log(JSON.stringify({families,lines,planes,traceChecks,overlaps}));
