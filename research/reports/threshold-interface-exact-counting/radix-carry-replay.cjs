'use strict';
const assert = require('node:assert/strict');
let z=0x614872a1;
const rnd=n=>{z=(Math.imul(z,1664525)+1013904223)>>>0; return (z>>>9)%n;};
const val=(a,b)=>a.reduce((c,x,i)=>c+x*BigInt(b[i]),0n);
function compile(w,t){
  const shift=w.reduce((s,x)=>s+(x<0n?-x:0n),0n);
  const u=w.map(x=>x<0n?-x:x), U=u.reduce((s,x)=>s+x,0n);
  t+=shift;
  if(t<=0n||t>U)return {constant:Number(t<=0n)};
  let B=2n; while(B<=BigInt(w.length+1))B*=2n;
  let H=B, L=1; while(H<=U){H*=B;L++;}
  const coeff=[], bias=[];
  for(let E=1n,j=0;j<L;j++,E*=B){
    coeff.push(u.map(x=>x/E%B)); bias.push((H-t)/E%B);
  }
  return {B,L,coeff,bias};
}
function state(s,v,B){
  const q=s%B+v/B;
  return q>=B?2:q===B-1n?1:0;
}
function unpackThreshold(bits,w,t,p){
  if(p.constant!==undefined)return {ref:Boolean(p.constant),branches:p.constant,sites:0,path:0,ties:0,generated:0};
  const y=bits.map((b,i)=>w[i]<0n?1-b:b);
  const {B,L,coeff,bias}=p;
  const raw=coeff.map((a,j)=>val(a,y)+bias[j]);
  const M=BigInt(w.length+1)*B;
  assert(raw.every(s=>0n<=s&&s<M));
  const pair=raw.map((s,j)=>s+M*(j?raw[j-1]:0n));
  const types=pair.map(q=>state(q%M,q/M,B));
  let c=0n,e=0,generated=0;
  for(let j=0;j<L;j++){
    c=(raw[j]+c)/B;
    e=types[j]===2?1:types[j]===1?e:0;
    assert.equal(c,raw[j]/B+BigInt(e));
    generated+=Number(types[j]===2);
  }
  const a=raw[L-1]/B;
  const branches=Number(a>0n)+types.reduce((n,g,j)=>n+Number(a===0n&&g===2&&types.slice(j+1).every(k=>k===1)),0);
  assert(branches===0||branches===1);
  assert.equal(Boolean(branches),c>0n);
  return {ref:c>0n,branches,sites:L,path:types.filter(s=>s===1).length,ties:Number(val(w,bits)===t),generated};
}
let assignments=0,sites=0,path=0,ties=0,generated=0,fixtures=0;
function replay(w,t,bitsets){
  fixtures++;
  const p=compile(w,t);
  for(const b of bitsets){
    const r=unpackThreshold(b,w,t,p);
    assert.equal(r.ref,val(w,b)>=t);
    assignments++;sites+=r.sites;path+=r.path;ties+=r.ties;generated+=r.generated;
  }
}
const all=m=>Array.from({length:1<<m},(_,p)=>Array.from({length:m},(_,i)=>(p>>>i)&1));
for(let m=1;m<=9;m++)for(let run=0;run<50;run++){
  const bitsets=all(m);
  const w=Array.from({length:m},()=>BigInt(rnd(10000)-5000));
  const t=val(w,bitsets[rnd(bitsets.length)])+BigInt(rnd(3)-1);
  replay(w,t,bitsets);
}
for(let m=3;m<=40;m++)for(let run=0;run<28;run++){
  const w=Array.from({length:m},(_,i)=>BigInt(rnd(1000)-500)*(1n<<BigInt(run%2===0?rnd(250):1+i%6)));
  const bits=Array.from({length:150},()=>w.map(()=>rnd(2)));
  replay(w,val(w,bits[rnd(bits.length)])+BigInt(rnd(3)-1),bits);
}
for(let k=2;k<=380;k+=7){
   const w=[4n**BigInt(k)-1n,1n,1n];
   replay(w,4n**BigInt(k),all(3));
}
console.log(JSON.stringify({fixtures,assignments,sites,path,ties,generated}));

let gateAssignments=0, gateTies=0, gateBranches=0, registers=0, packTests=0, filterFixtures=0;
for (let n=2;n<=8;n++) for(let f=0;f<17;f++) {
  const m=2+rnd(6);
  const w=Array.from({length:m},()=>BigInt(rnd(200)-100));
  const g=Array.from({length:m},()=>Array.from({length:n},()=>BigInt(rnd(19)-9)));
  const b0=g.map(()=>BigInt(rnd(9)-4));
  const bits=all(n).map(y=>g.map((a,i)=>Number(val(a,y)>=b0[i])));
  const t=val(w,bits[rnd(bits.length)]);
  const p=compile(w,t);
  if(p.constant!==undefined) continue;
  filterFixtures++;
  const {B,L,coeff,bias}=p, M=BigInt(m+1)*B, N=Number(M);
  const rejectGen=new Uint8Array(N*N), rejectProp=new Uint8Array(N*N);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++){
    const code=x+N*y;
    const q=Math.floor(x/Number(B)), qprev=Math.floor(y/Number(B));
    rejectGen[code]=Number(x+qprev<(q+1)*Number(B));
    rejectProp[code]=Number(x+qprev!==(q+1)*Number(B)-1);
  }
  const packed=coeff.map((row,j)=>row.map((a,i)=>a+M*(j?coeff[j-1][i]:0n)));
  const packedBias=bias.map((a,j)=>a+M*(j?bias[j-1]:0n));
  const perBranch=Array(L+1).fill(0);
  let exact=0;
  for(const raw of bits){
    const y=raw.map((b,i)=>w[i]<0n?1-b:b);
    const sa=val(coeff[L-1],y)+bias[L-1];
    const codes=packed.map((a,j)=>Number(val(a,y)+packedBias[j]));
    registers+=codes.length;
    perBranch[0]+=Number(sa>=B);
    let hits=Number(sa>=B);
    for(let j=0;j<L;j++) {
      if(sa>=B||rejectGen[codes[j]]) continue;
      let ok=true;
      for(let k=j+1;k<L;k++){
        packTests++;
        if(rejectProp[codes[k]]) {ok=false; break;}
      }
      if(ok){hits++;perBranch[j+1]++;}
    }
    assert.equal(hits,Number(val(w,raw)>=t));
    exact+=Number(val(w,raw)>=t);
    gateAssignments++;gateTies+=Number(val(w,raw)===t);
  }
  assert.equal(perBranch.reduce((a,b)=>a+b,0),exact);
  gateBranches+=perBranch.filter(x=>x>0).length;
}
console.log(JSON.stringify({filterFixtures,gateAssignments,gateTies,gateBranches,registers,packTests}));

let marginalOrders=0, pairedInputs=0, histograms=0, bucketComparisons=0;
for (let r=2;r<=12;r++){
  const K=Math.floor(r/2)+1, m=r+2+2*K;
  let B=2n; while(B<=BigInt(m+1)) B*=2n;
  const L=r+3;
  const place=Array.from({length:L},(_,j)=>B**BigInt(j));
  const W0=1n+(B-1n)*place[1]+(B-2n)*place.slice(2,-1).reduce((x,y)=>x+y,0n);
  const D=(B-1n)*place.slice(0,-1).reduce((x,y)=>x+y,0n)+(B-3n-BigInt(K))*place.at(-1);
  const w=[W0,B,...place.slice(2,-1),...Array(2*K).fill(place.at(-1))];
  const t=B**BigInt(L)-D;
  const p=compile(w,t);
  assert.equal(p.B,B);assert.equal(p.L,L);
  const hist=Array.from({length:r+1},()=>new Int16Array(1<<r));
  const hit=[0,0];
  for(let mask=0;mask<1<<r;mask++){
    const x=Array.from({length:r},(_,j)=>(mask>>>j)&1);
    const h=x.reduce((a,b)=>a+b,0);
    for(let side=0;side<2;side++){
      const cuts=Array.from({length:K},(_,j)=>2*j+side);
      const bits=[1,1,...x,...cuts.flatMap(k=>[Number(h>=k),Number(h<=k)])];
      const raw=p.coeff.map((a,j)=>val(a,bits)+p.bias[j]);
      const variable=raw.slice(2).map((s,i)=>Number(s-(i===r?B-3n:2n*B-3n)));
      assert.deepEqual(variable,[...x,Number(h%2===side)]);
      hit[side]+=Number(val(w,bits)>=t);
      pairedInputs++;
      for(let del=0;del<=r;del++){
        let bucket=0;
        for(let j=0;j<=r;j++)if(j!==del)bucket=2*bucket+variable[j];
        hist[del][bucket]+=side===0?1:-1;
      }
    }
  }
  for(const row of hist){
    histograms++;
    for(const c of row){assert.equal(c,0);bucketComparisons++;}
  }
  assert.equal(hit[r%2],1);
  assert.equal(hit[1-r%2],0);
  marginalOrders++;
}
console.log(JSON.stringify({marginalOrders,pairedInputs,histograms,bucketComparisons}));

