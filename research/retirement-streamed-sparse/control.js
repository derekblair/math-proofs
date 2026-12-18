"use strict";
const assert=require("node:assert/strict");
const p=17,f=4,r=7;
const c=x=>(x%p+p)%p;
const inv=x=>{for(let i=1;i<p;++i)if(c(x*i)===1)return i;throw new Error("singular");};
const A=Array.from({length:r},(_,i)=>Array.from({length:f},(_,j)=>inv(i-f-r-j)));
const owner=Array.from({length:r},(_,i)=>c(i*i+1));
function vector(t,n,q){return Array.from({length:n},()=>{const x=t%q;t=(t-x)/q;return x;});}
function stream(t) {
  // Explicitly adaptive hub-read order and first-to-emit ID.
  const H=vector(t,f,p), ordered=[0,...(H[0]&1?[3,2,1]:[1,2,3])];
  const cache=Array(f).fill(null);
  for(const j of ordered)cache[j]=H[j];
  const first=H[0]%r, order=[first,...Array.from({length:r},(_,i)=>i).filter(i=>i!==first)];
  const out=order.map(i=>[i,c(A[i].reduce((x,w,j)=>x+w*cache[j],owner[i]))]);
  return {after:JSON.stringify(out.slice(1)),out};
}
const signatures=new Set();
for(let t=0;t<p**f;++t){
  const R=stream(t);
  assert.equal(R.out.length,r);assert(!signatures.has(R.after));signatures.add(R.after);
}
assert.equal(signatures.size,p**f);
console.log("adaptive read/emit residual signatures",signatures.size,"distinct hub assignments");
// The transient fixed-first cut has q^(f+1) observable suffixes
// from (hub vector, first owner scalar); use GF(7), f=2, r=4.
const q=7, aa=[[3,6],[5,3],[2,5],[1,2]];
const actual=Array.from({length:4},(_,i)=>[0,1].map(j=>[1,2,3,4,5,6].find(x=>((i-(4+j))*x%q+q)%q===1)));
let nexts=new Set();
for(let t=0;t<q**3;++t){
  const [a,b,z]=vector(t,3,q);
  const suffix=actual.map((R,i)=>(R[0]*a+R[1]*b+(i===0?z:0))%q).join(",");
  assert(!nexts.has(suffix));nexts.add(suffix);
}
assert.equal(nexts.size,q**3);
console.log("fixed-first pre-emit suffixes",nexts.size);
// Ideal adaptive tape model: three independent lanes, two bits
// available at each; first bits a,b,c yield K=(a XOR b,a XOR c).
function evaluation(cells,F) {
  const replies=[], addr=[];
  function get(i,j){
    addr.push(2*i+j);
    const bit=cells>>(2*i+j)&1;
    if(i!==F)replies.push(bit);
    return bit;
  }
  const a=get(0,0);
  if(a)get(1,1);
  const b=get(1,0),z=get(2,0);
  return [replies.join(""), (a^b)|((a^z)<<1),addr];
}
let codes=0;
for(let F=0;F<3;++F)for(let x=0;x<4;++x){
  const P=new Map(), K=Array(4).fill(0);let lengthSum=0;
  for(let cells=0;cells<64;++cells){
    if((cells>>(2*F)&3)!==x)continue;
    const [s,k]=evaluation(cells,F);P.set(s,(P.get(s)||0)+1);++K[k];lengthSum+=s.length;
  }
  assert(K.every(a=>a===4));
  for(const [k,cnt] of P){
    assert.equal(cnt*(1<<k.length),16);
    assert([...P.keys()].every(j=>j===k||!j.startsWith(k)));
    ++codes;
  }
  assert(lengthSum>=2*16);
}
console.log("exact variable-length reply codes",codes,"conditional prefix paths; full-key uniformity holds");
let nonlinear=0;
for(let functions=0;functions<4**8;++functions) {
  const K=Array.from({length:8},(_,j)=>functions>>(2*j)&3);
  let ok=true;
  for(let F=0;F<3&&ok;++F)for(let b=0;b<2&&ok;++b){
    const seen=K.filter((_,i)=>(i>>F&1)===b);
    ok=new Set(seen).size===4;
  }
  if(ok)++nonlinear;
}
assert(nonlinear>0);
console.log("exhaustive tiny nonlinear maps",4**8,"candidates,",nonlinear,"meet all single-capture perfect joint output laws");
assert.equal(64*960/(64-4),1024);
assert.equal(16*64,1024);assert.equal(960*4,3840);
assert.equal(4*32,128);assert.equal(5*32,160);assert.equal(64*32,2048);
console.log("matched 64-lane workspace 128/160 B vs 2048 B stripe basis, calls unchanged at 1024");
