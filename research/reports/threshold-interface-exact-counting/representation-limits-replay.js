"use strict";
function assert(c,s){if(!c)throw Error(s);}
const range=n=>Array.from({length:n},(_,i)=>i);
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function testFamily(D,m,randomRect=0){
  const S=range(D**m).map(v=>range(m).map(i=>Math.floor(v/D**i)%D));
  const U=range(D).reduce((x,j)=>x*BigInt(j+1)/gcd(x,BigInt(j+1)),1n);
  const costScale=U**BigInt(m), caps=4n**BigInt(m);
  const w=(x,y)=>x.reduce((z,X,i)=>z*(U/BigInt(1+Math.abs(X-y[i]))),1n);
  const H=range(D).reduce((x,j)=>x+U/BigInt(j+1),0n);
  const W=2n*BigInt(D+1)*H-3n*BigInt(D)*U;
  const literalTotal=S.reduce((z,x)=>z+S.reduce((a,y)=>a+w(x,y),0n),0n);
  assert(literalTotal===W**BigInt(m),'harmonic total');
  let checked=0,pairs=0;
  function check(X,Y){
    if(!X.length||!Y.length)return;
    const p=range(m).map(i=>Math.max(...X.map(x=>x[i])));
    const q=range(m).map(i=>Math.min(...X.map(x=>x[i])));
    const types=range(m).map(i=>p[i]<=Math.min(...Y.map(y=>y[i])) ? 1
      : q[i]>Math.max(...Y.map(y=>y[i])) ? 0 : -1);
    if(types.includes(-1))return;
    let mass=0n;
    for(const x of X)for(const y of Y){
      for(let i=0;i<m;i++){
        const a=types[i]?p[i]-x[i]:x[i]-q[i];
        const b=types[i]?y[i]-p[i]:q[i]-1-y[i];
        assert(a>=0&&b>=0&&1+Math.abs(x[i]-y[i])===a+b+(types[i]?1:2),'bad gap map');
      }
      mass+=w(x,y);pairs++;
    }
    assert(2n*mass<=caps*BigInt(X.length+Y.length)*costScale,'negative dual slack');
    checked++;
  }
  if(!randomRect){
    const set=range(1<<S.length).slice(1).map(mask=>S.filter((_,i)=>mask>>i&1));
    for(const X of set)for(const Y of set)check(X,Y);
  } else {
    for(let j=0;j<randomRect;j++){
      const p=range(m).map(()=>rand(D)), types=range(m).map(()=>rand(2));
      const AllX=S.filter(x=>types.every((t,i)=>t?x[i]<=p[i]:x[i]>=p[i]));
      const AllY=S.filter(x=>types.every((t,i)=>t?x[i]>=p[i]:x[i]<p[i]));
      const q=F=>range(Math.min(32,F.length)).map(()=>F[rand(F.length)]);
      check([...new Set(q(AllX))],[...new Set(q(AllY))]);
    }
  }
  return {D,m,checked,pairs};
}
let seed=0x9c9f783d;function rand(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%k;}
const covers=[...range(6).map(i=>[i+2,1,0]),[2,2,0],[2,3,0],[4,2,1200],[8,2,1000],[16,2,1000],[6,3,1250]].map(([d,m,r])=>testFamily(d,m,r));
let comparisons=0,fReq=0;
for(let t=0;t<210;t++){
  const n=1+rand(5), k=1+rand(4);
  const formula=range(1+rand(6)).map(()=>range(n).flatMap(i=>{
    const v=rand(3);return v===0?[]:[[i,v===1]];
  }));
  let sat=0,joint=0;
  for(let assignment=0;assignment<1<<n;assignment++){
    const gate=formula.map(c=>c.some(([i,positive])=>Boolean(assignment>>i&1)===positive));
    const f=gate.every(Boolean);if(f)sat++;
    for(let x=0;x<1<<k;x++)for(let y=0;y<1<<k;y++){
      const pred=f&&(x&y)===0;
      const gates=[...gate,...range(k).map(i=>(((x>>i)&1)+((y>>i)&1))<=1)];
      const isZero=gates.filter(g=>!g).length===0;
      assert(pred===isZero,'normalization reduction');
      if(pred)joint++;
      comparisons++;
    }
  }
  assert(joint===sat*3**k,'joint count');
  fReq+=Number(sat>0);
}
console.log(JSON.stringify({covers,formulas:210,satisfiable:fReq,comparisons}));
