'use strict';
const assert=require('node:assert/strict');
const P=['012','021','102','120','201','210'];
const U=[7n,302n,237n,171n,247n,36n],L=[66n,397n,192n,43n,233n,69n];
const sum=a=>a.reduce((x,y)=>x+y,0n);
function sanity(v) {
  assert.equal(sum(v),1000n);
  for(let i=0;i<3;i++)for(const t of [true,false]){
    const X=p=>(p.indexOf(i)<p.indexOf((i+1)%3))===t;
    const Y=p=>(p.indexOf(i)<p.indexOf((i+2)%3))===t;
    const count=e=>sum(v.filter((_,i)=>e(P[i])));
    assert(count(p=>X(p)&&Y(p))*1000n>count(X)*count(Y));
  }
  assert(10000n*(v[0]+v[1])>2877n*1000n);
}
sanity(U);sanity(L);
let q=U[0]+U[1],rho=1000n+L[0]+L[1],Z=1000000n+q*rho;
const uW=U.map((v,i)=>v*(i<2?1000n+rho:1000n));
const lW=L.map((v,i)=>v*(i<2?1000n+2n*q:1000n+q));
assert.equal(Z,sum(uW));assert.equal(Z,sum(lW));
for(const failure of [Z-1000000n,1000n*sum(U.slice(3)),1000n*(U[2]+U[3]+U[5]),
 (1000n+q)*sum(L.slice(3)),(1000n+q)*(L[2]+L[3]+L[5]),
 uW[0]+uW[2]+uW[3],lW[0]+lW[2]+lW[3]])assert(3n*failure<Z);

const heads=[0,3,6];
function extensions(d) {
  const out=[];
  function go(S,w){
    if(w.length===d.length){out.push(w);return;}
    for(let i=0;i<d.length;i++)if(!(S>>i&1)&&!(d[i]&~S))go(S|1<<i,[...w,i]);
  }
  go(0,[]);return out;
}
let seed=3848;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
let exts=0, early=0, ordinary=0;
for(let run=0;run<=900;run++){
  const d=[0,1,2,0,8,16,0,64,128];
  if(run===0){d[1]|=8;d[4]|=64;d[7]|=1;} // connected, with no head-released vertex
  else {
    const placed=[0,3,6],remaining=[1,2,4,5,7,8];
    while(remaining.length) {const choose=remaining.filter(i=>placed.includes(i-1));const i=choose[rng(choose.length)];
      for(const j of placed)if(rng(5)===0)d[i]|=1<<j;
      remaining.splice(remaining.indexOf(i),1);placed.push(i);
    }
  }
  const words=extensions(d),good=new Set(words.map(w=>w.join(','))),bulk=Array(6).fill(0n),eps=Array(6).fill(0n);
  for(const w of words){
    const p=String(w.filter(i=>heads.includes(i)).map(i=>heads.indexOf(i))).replaceAll(',','');
    const j=P.indexOf(p);assert(j>=0);exts++;
    if(heads.includes(w[1])){
      const a=w.slice();[a[0],a[1]]=[a[1],a[0]];assert(good.has(a.join(',')));bulk[j]++;ordinary++;
    }else{eps[j]++;early++;}
  }
  if(run===0)assert.equal(sum(eps),0n);
  assert.equal(bulk[0],bulk[2]);assert.equal(bulk[1],bulk[4]);assert.equal(bulk[3],bulk[5]);
  assert.equal(sum(bulk)+sum(eps),BigInt(words.length));
  const [A,B,C,D,E,F]=eps,x=bulk[0],y=bulk[1],z=bulk[3];
  const [a,b,c,d0,e,g]=bulk.map((v,i)=>v+eps[i]), r=BigInt(100+rng(70));
  const actual=(100n+r)*(a-2n*b)+100n*(c+d0-2n*e-2n*g);
  const formula=(200n+r)*(x-2n*y)-100n*z+(100n+r)*(A-2n*B)+100n*(C+D-2n*E-2n*F);
  assert.equal(actual,formula);
}
console.log({posets:901,exts,early,ordinary,abstractTests:{shepp:12,strictMargins:7}});
