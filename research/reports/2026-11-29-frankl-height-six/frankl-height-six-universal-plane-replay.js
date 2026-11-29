'use strict';
const A = require('node:assert/strict');
const pop=x=>x===0?0:1+pop(x&(x-1));
const sub=(a,b)=>(a&b)===a;
let seed=18221n;
const rnd=k=>{seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);return Number((seed>>32n)%BigInt(k));};
let valid=0, coversTwo=0, coversThree=0, outsideChecks=0, bucketChecks=0;
for(let trial=0;trial<12000;trial++){
  const d=4+rnd(4), U=(1<<(3+d))-1, P=7, E=U^P;
  const basis=[8,16,32,64], B=120;
  const assigned=Array.from({length:d-4},()=>1+rnd(15));
  const planes=basis.map((b,i)=>(B^b)|assigned.reduce((s,m,j)=>s|(m>>i&1?1<<(7+j):0),0));
  const gen=new Set([0,1,3,P,...planes]);
  for(let j=0;j<6;j++){
    let x=P|(rnd(1<<d)<<3);
    if(x!==U && trial%4>=1)gen.add(x);
    x=rnd(U+1);
    if(x!==U && trial%4>=2)gen.add(x);
  }
  if(trial%5!==0)gen.add(E);
  const G=new Set([0]);
  for(const x of gen){for(const y of [...G])G.add(x&y);G.add(x);}
  const F=[...G].sort((x,y)=>pop(x)-pop(y)), rank=new Map();
  for(const x of F)rank.set(x,x===0?0:1+Math.max(...F.filter(y=>y!==x&&sub(y,x)).map(y=>rank.get(y))));
  if(rank.get(P)!==3||Math.max(...rank.values())>5||planes.some(x=>rank.get(x)!==3))continue;
  const C=x=>{const a=F.filter(y=>sub(x,y));return a.length?a.reduce((x,y)=>x&y):null;};
  const c=C(B);
  if(c!==null&&rank.get(c)<4)continue;
  valid++;
  const inter2=[], inter3=[];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const x=planes[i]&planes[j];
    A.equal(rank.get(x),2);inter2.push(x);
    for(let k=j+1;k<4;k++){
      const y=x&planes[k];
      A.equal(rank.get(y),1);A.equal(y&P,0);inter3.push(y);
    }
  }
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)A.equal(inter3[i]&inter3[j],0);
  const R=F.filter(x=>!sub(P,x)), z=x=>pop(x&B);
  const all4=R.filter(x=>z(x)===4).length;
  const D=R.reduce((s,x)=>s+Math.max(0,3-z(x)),0);
  A.equal(D,3*R.length-R.reduce((s,x)=>s+z(x),0)+all4);
  const bad=R.filter(x=>z(x)!==3);
  A.ok(bad.length<=D+all4);
  let min=4;
  for(let i=3;i<3+d;i++){
    const y=1<<i;
    if(!sub(y,E))continue;
    const k=planes.filter(x=>sub(y,x)).length;
    min=Math.min(min,k);outsideChecks++;
    for(const [j,T] of planes.entries()){
      const f=R.filter(x=>(x&B)===(B^basis[j])&&sub(y,x));
      if(!sub(y,T))A.ok(f.length<=3+d);
      bucketChecks++;
    }
  }
  if(min>=2){A.ok(sub(E,inter2.reduce((a,b)=>a|b,0)));coversTwo++;}
  if(min>=3){
    A.equal(E,inter3.reduce((a,b)=>a|b,0));
    A.ok(F.filter(x=>sub(P,x)).length<=16);coversThree++;
  }
}
A.ok(valid>100&&coversTwo>20&&coversThree>20);
for(let i=0n;i<50000n;i++){
  const n=7n+i*i, t=100n+7n*i;
  const p=(3n*t+11n*n)/5n+1n;
  A.ok(5n*p>3n*t+11n*n);
  A.ok(t-n>4n*t-5n*p+10n);
  const q=(2n*t+11n*n)/4n+1n;
  A.ok(t-n>3n*t-4n*q+10n);
  A.ok(2n*q-t-3n*n>n);
}
console.log(JSON.stringify({valid,coversTwo,coversThree,outsideChecks,bucketChecks,marginCases:50000}));
