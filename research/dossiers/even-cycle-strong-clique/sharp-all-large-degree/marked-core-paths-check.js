"use strict";
const assert = require("node:assert/strict");
let seed=98743211;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
function path(s,b,one,u,v) {
  const Used=new Set([u,v]), L=Array.from({length:b},(_,i)=>s+i);
  const p=Array.from({length:s},(_,i)=>i).filter(i=>i!==u&&i!==v);
  if(u<s)p.unshift(u);
  if(v<s)p.push(v);
  function grab(...roots) {
    const a=L.find(w=>!Used.has(w)&&roots.every(r=>!one[r].has(w)));
    if(a===undefined)throw Error("candidate pool");
    Used.add(a);return a;
  }
  let out=[], gap=-1, omit=0;
  if(u>=s) {
    const w=grab(p[0]);out.push(u,w);gap=1;++omit;
  }
  for(let i=0;i<p.length;i++){
    out.push(p[i]);
    if(i+1<p.length){
      if(gap===-1&&v<s){
        out.push(grab(p[i]));gap=out.length;out.push(grab(p[i+1]));
      }else out.push(grab(p[i],p[i+1]));
    }
  }
  if(v>=s){
    out.push(grab(p.at(-1)),v);++omit;
    if(gap===-1)gap=out.length-1;
  }
  const remainder=L.filter(x=>!Used.has(x));
  assert(remainder.length>=omit);
  out.splice(gap,0,...remainder.slice(omit));
  return out;
}
let orders=0, arithmetic=0;
for(let s=1;s<=15;s++)for(let rep=0;rep<18;rep++){
  const b=s+5+rand(22), q=s+b, d=(b-s-3)>>1;
  const one=Array.from({length:s},()=>{
    const arr=Array.from({length:b},(_,i)=>s+i);
    for(let j=arr.length-1;j>0;j--){const k=rand(j+1);[arr[j],arr[k]]=[arr[k],arr[j]]}
    return new Set(arr.slice(0,d));
  });
  for(let u=0;u<q;u++)for(let v=u+1;v<q;v++){
    const seq=path(s,b,one,u,v);
    assert.equal(seq[0],u);assert.equal(seq.at(-1),v);
    assert.equal(new Set(seq).size,seq.length);
    let wt=0;
    for(let i=1;i<seq.length;i++){
      const x=Math.min(seq[i-1],seq[i]),y=Math.max(seq[i-1],seq[i]);
      assert(y>=s);wt+=x<s&&!one[x].has(y)?2:1;
    }
    assert.equal(wt,q+2*s-3);++orders;
  }
}
for(let k=17;k<=3000;k++){
 const K=k-1,n=2*k-1,r=Math.floor(Math.sqrt(K)),z=r>>1;
 for(let l=2;l<k-1;l+=2){
  const q=n-l,s=l/2,b=q-s;
  if(l>=2*r) assert(l*(l-1)/2-1>=l*z);
  else {
    assert(b-s>=5);
    assert(l*(q-1)>=l*z);
    assert(s*(s+1)/2+K-l>=l*z);
  }
  ++arithmetic;
 }
}
console.log({orders,arithmetic});
