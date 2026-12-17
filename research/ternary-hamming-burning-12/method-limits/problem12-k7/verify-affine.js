"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const N = 22;
const C = Array.from({length:N+1},()=>Array(N+1).fill(0));
for(let n=0;n<=N;n++){
  C[n][0]=C[n][n]=1;for(let t=1;t<n;t++)C[n][t]=C[n-1][t-1]+C[n-1][t];
}
const comp=Array.from({length:N+1},(_,n)=>{
  const out=[];for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++)out.push([a,b,n-a-b]);return out;
});
const add=x=>x.reduce((a,b)=>a+b,0);
const multi=h=>C[add(h)][h[0]]*C[h[1]+h[2]][h[1]];
function convolve(a,b) {
  const c=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return c;
}
const memo=new Map();
function local(h){
  const key=h.join();
  if(memo.has(key))return memo.get(key);
  const n=add(h), out=new Map();
  // Fix tested-word positions inside each letter class. Count possible center
  // words of a given histogram using columns; divide by center multiplicity
  // and multiply by tested-word multiplicity via a double count.
  for(const z of comp[n]){
    const d=Array(n+1).fill(0);
    for(const a of comp[h[0]]){
      if(a.some((v,i)=>v>z[i]))continue;
      for(const b of comp[h[1]]){
        const c=z.map((v,i)=>v-a[i]-b[i]);if(c.some(v=>v<0))continue;
        d[a[0]+b[1]+c[2]]+=multi(a)*multi(b)*multi(c);
      }
    }
    const values=d.map(v=>{
      const numerator=BigInt(v)*BigInt(multi(h)), denominator=BigInt(multi(z));
      assert.equal(numerator%denominator,0n);
      const value=Number(numerator/denominator);
      assert(Number.isSafeInteger(value));
      return value;
    });
    assert.equal(add(values),multi(h));
    out.set(values.join(),values);
  }
  const ret=[...out.values()];memo.set(key,ret);return ret;
}
function envelope(bank,rev){
  const n=bank[0].length, tail=Array(n+1).fill(0);
  for(const d of bank){
    let s=0;for(let j=n-1;j>=0;j--){s+=d[rev?n-1-j:j];tail[j]=Math.max(s,tail[j]);}
  }
  return tail.slice(0,n).map((v,j)=>v-tail[j+1]);
}
const cache=new Map();
function capacity(h,mode){
  const key=mode+":"+h.map(m=>m.slice().sort().join()).sort().join("|");
  if(cache.has(key))return cache.get(key);
  const W=h.map(local);let ret;
  if(mode==="envelope"){
    const up=W.map(a=>envelope(a,false)).reduce(convolve,[1]);
    const dn=W.map(a=>envelope(a,true)).reduce(convolve,[1]);
    ret=3*(up.reduce((s,v,j)=>s+Math.max(0,j-11)*v,0)+dn.reduce((s,v,j)=>s+Math.max(0,j-18)*v,0));
  }else{
    assert.equal(mode,"exact");
    let list=[[1]];
    for(const local of W) {
      const s=new Map();
      for(const a of list)for(const b of local){const d=convolve(a,b);s.set(d.join(),d);}
      list=[...s.values()];
    }
    const maxima=Array(15).fill(0);
    for(const d of list)for(let i=4;i<=14;i++){
      const bad=d.reduce((sum,v,j)=>sum+((j<8-i||j>7+i)?v:0),0);
      maxima[i]=Math.max(maxima[i],bad);
    }
    ret=3*add(maxima);
  }
  cache.set(key,ret);return ret;
}
const all=new Set();
for(const sign of [-1,1])for(const p of comp[N])if(p[0]<=p[1]&&p[1]<=p[2])all.add(sign+":"+p.join());
const total=all.size, modes={exact:0,envelope:0};
for(const line of fs.readFileSync(process.argv[2]||"AFFINE-CERT.tsv","utf8").trim().split("\n")){
  const [s,p,mode,flat,X,Y]=line.split("\t"), sign=Number(s), size=p.split(",").map(Number);
  assert(all.delete(sign+":"+size.join()));
  const t=flat.split(",").map(Number), h=[t.slice(0,3),t.slice(3,6),t.slice(6,9)];
  assert.deepEqual(h.map(add),size);
  for(const i of [1,2,3]) {
    const sg=i===1?0:i===2?1:sign;
    for(let d=0;d<3;d++){
      const v=h.reduce((acc,g,r)=>acc+g[(d+sg*r+3)%3],0);
      assert(8-i<=v&&v<=7+i);
    }
  }
  const mass=h.reduce((n,x)=>n*multi(x),1), bound=capacity(h,mode);
  assert.equal(mass,Number(X));assert.equal(bound,Number(Y));assert(mass>bound);
  modes[mode]++;
}
assert.equal(all.size,0);assert.equal(total,104);
console.log(JSON.stringify({total,modes,localStates:memo.size,cachedCosts:cache.size}));
