"use strict";
const assert = require("node:assert/strict");
const data = require("./zero-load-coefficients.json");
const V = Array.from({length:96},(_,i)=>i);
const sequence = (n,f) => Array.from({length:n},(_,i)=>f(i));
const dist = (x,y)=>(x>y?x-y:y-x);
function green(p,x,y){
  if (x===y) return false;
  const i=x>>1,j=y>>1,px=x%2===p,py=y%2===p;
  if (px && py) {
    if ((i>>4)!==(j>>4)) return false;
    if(i<16) return dist(i,j)!==8;
    const u=i%16,v=j%16;
    return u<14&&v<14 ? dist(u,v)!==1&&dist(u,v)!==13 : u<14||v<14;
  }
  if (!px&&!py) return i>=2&&j>=2&&(dist(i,j)<=7||dist(i,j)>=39);
  const b=px?i:j,a=px?j:i;
  return a===0&&b>=16&&b<30||a===1&&b>=32&&b<46;
}
for(const p of [0,1]){
  const actualB=x=>x%2!==p;
  const D=V.map(x=>V.filter(y=>x===y||green(p,x,y)));
  const F=D[62+p].map(x=>[x-1,x+1]);
  const expects=sequence(14,j=>[31+2*j+p,33+2*j+p]).concat([[61+p,63+p]]);
  assert.deepEqual(F,expects);
  const R=[33,37,41,45,49,53,57,61].map(x=>x+p);
  assert(F.every(e=>e.some(x=>R.includes(x))));
  assert(R.every(x=>F.some(e=>e.includes(x)&&e.filter(y=>R.includes(y)).length===1)));
  for(const x of R){
    const z=D.filter(d=>d.includes(x));
    assert.equal(z.length,15);
    assert.equal(new Set(z.map(xs=>xs.join(","))).size,15);
    assert(z.every(d=>d.length===15&&d.every(actualB)));
  }
  const parity=p===0?"evenTarget":"oddTarget", rows=data[parity];
  assert.equal(rows.length,15);
  let w=0,C=1n,C8=1n,n=0;
  for(const [,c] of rows){
    for(const [key,value] of Object.entries(c)){
      assert.match(key,/^[0-9]+,[0-9]+$/);
      assert(Number.isSafeInteger(value)&&value>=0);
      const [z,r]=key.split(",").map(Number);
      assert(z+r>0&&z+r<=15);
    }
    // P0 uses the explicit constant one plus these nonnegative load coefficients.
    w+=c["14,1"]??0;
    if(c["0,11"]>0){
      C*=BigInt(c["0,11"]);
      C8*=sequence(8,i=>BigInt(c["0,"+(i+8)]??0)).reduce((a,b)=>a+b,0n);
      n++;
    }
  }
  assert.equal(w,45);
  assert.equal(n,14);
  assert.equal(C,p===0?1055719526400000n:55564185600000n);
  assert.equal(C8,p===0?25023935733475130173754334982064131236000n:18656120331265896207352075186417948524000n);
}
console.log("both local graph bridges, sixteen positive-site loads and snapshot constants PASS");
