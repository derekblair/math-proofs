"use strict";
const assert=require("node:assert/strict");
const {compressed,explicit}=require("./chain-count.cjs");
const base=[0,0,1,1,2,4,3,6,1,8,16,24];
const cases=[
  [30,8,false],[400,8,false],[10000,8,false],
  [30,8,true],[400,8,true],[10000,8,true],
  [30,12,true],[400,12,true],[4000,12,true]
];
const med=a=>a.slice().sort((x,y)=>x-y)[a.length>>1];
console.log(JSON.stringify({node:process.version,arch:process.arch,repeats:9,warmups:3}));
for(const [n,r,varied] of cases){
  const N=BigInt(n),p=base.slice(0,r);
  const a=p.map((_,i)=>varied?[BigInt(Math.floor(i*n/(r*5))),N-BigInt(Math.floor(i*n/(r*4)))]:[0n,N]);
  let x,y;
  for(let j=0;j<3;j++){x=compressed(N,a,p);y=explicit(N,a,p);}
  assert.equal(x.count,y.count);
  const bs=[],ls=[];
  const run=(f,o)=>{const t=process.hrtime.bigint(),c=f(N,a,p).count;const dt=process.hrtime.bigint()-t;assert.equal(c,x.count);o.push(Number(dt)/1e6);};
  for(let j=0;j<9;j++){if(j%2===0){run(compressed,bs);run(explicit,ls);}else{run(explicit,ls);run(compressed,bs);}}
  console.log(JSON.stringify({n,r,varied,blocks:x.blocks,compressed_ms:med(bs),explicit_ms:med(ls),
    ratio:med(ls)/med(bs),compressed_raw_ms:bs,explicit_raw_ms:ls}));
}
