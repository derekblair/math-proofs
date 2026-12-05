// Run: node coord4-marginal-sparsification-verify.js
const assert = require('node:assert/strict');
const pop = v => { let n=0; for(;v;v&=v-1) ++n; return n; };
const T = (a,b) => a+b===0 ? 3 : (a+b)%3;
let projectionChecks=0, literalChecks=0;
for(let d=1;d<=10;++d){
  const n=1<<d, A=Array.from({length:n},(_,i)=>i);
  const C=[A.filter(v=>pop(v)%2===0),A.filter(v=>pop(v)%2===1)];
  for(let s=0;s<n-1;++s){
    const hist=C.map(ar=>{const m=new Map();for(const v of ar){const z=v&s;m.set(z,(m.get(z)||0)+1);}return m;});
    assert.equal(hist[0].size,1<<pop(s)); assert.equal(hist[0].size,hist[1].size);
    for(const [v,h] of hist[0]){assert.equal(h,hist[1].get(v));assert.equal(h,1<<(d-pop(s)-1));}
    ++projectionChecks;
  }
  if(d<=8){
    const ct=[0,0];
    for(const a of A) for(const b of A){
      const image=Array.from({length:d},(_,i)=>T((a>>i)&1,(b>>i)&1));
      for(let p=0;p<2;++p) for(const c of C[p]){
        if(image.every((x,i)=>x===(((c>>i)&1)?0:3))) ++ct[p];
        ++literalChecks;
      }
    }
    assert.deepEqual(ct,[1,0]);
  }
}
let seed=91341;
const rnd=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0; return (seed>>>8)%n;};
let reconstructions=0, oracleQueries=0;
for(let d=2;d<=10;++d) for(let width=1;width<=d;++width) for(let r=0;r<6;++r){
  const mass=r===0?0:r===1?(1<<width)-1:rnd(1<<width);
  const input=Array.from({length:mass},()=>Array.from({length:d},()=>rnd(4)).join(""));
  const out=new Map(); let count=0;
  function visit(fiber,m,k){
    if(!m)return;
    assert(m<2**k);
    const observed=Array.from({length:d},()=>new Uint32Array(4));
    const matches=w=>fiber.every(([i,v])=>+w[i]===v);
    for(let j=0;j<d;++j){
      const fixed=fiber.find(([i])=>i===j);
      if(fixed){observed[j][fixed[1]]=m;continue;}
      assert(fiber.length+1<=width); ++count;
      // Query raw marginal on fiber's coordinate set plus j, then use its fixed bins.
      for(const w of input)if(matches(w))++observed[j][w[j]];
      for(const [w,h] of out)if(matches(w))observed[j][w[j]]-=h;
    }
    let split=null;
    for(let i=0;i<d&&!split;++i){
      assert.equal(observed[i].reduce((a,b)=>a+b,0),m);
      const v=[0,1,2,3].filter(v=>observed[i][v]);
      if(v.length>=2){
        v.sort((a,b)=>observed[i][a]-observed[i][b]);
        split=[i,v[0],observed[i][v[0]]];
      }
    }
    if(!split){
      const w=observed.map(hist=>hist.findIndex(h=>h>0)).join("");
      assert(!out.has(w)); out.set(w,m); return;
    }
    const [i,v,h]=split; visit([...fiber,[i,v]],h,k-1); visit(fiber,m-h,k);
  }
  visit([],mass,width);
  const want=new Map();for(const w of input)want.set(w,(want.get(w)||0)+1);
  assert.deepEqual(out,want);assert(count<=d*Math.max(0,2*want.size-1));
  ++reconstructions;oracleQueries+=count;
}
console.log({projectionChecks,literalChecks,reconstructions,oracleQueries});
