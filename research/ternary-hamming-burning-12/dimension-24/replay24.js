"use strict";
const fs = require("node:fs");
const assert = require("node:assert/strict");
const N = 24;
const TY = [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[0,1,2]];
const C = Array.from({length:N+1},() => Array(N+1).fill(0));
for (let n=0;n<=N;n++) {
  C[n][0]=C[n][n]=1;
  for(let i=1;i<n;i++) C[n][i]=C[n-1][i-1]+C[n-1][i];
}
const triple=new Map();
for (const line of fs.readFileSync(process.argv[2]||"H24-CERT.tsv","utf8").trim().split("\n")) {
  const aa=line.split("\t");
  const p=aa[0].split(",").map(Number);
  const ty=aa[1], m=aa[2].split(",").map(Number), x=Number(aa[3]), y=Number(aa[4]);
  assert.equal(p.length,5);
  const cut=Number(aa[5]||0);
  if(!cut)assert.equal(m.length,15);
  assert(!triple.has(p.join(",")));
  triple.set(p.join(","),{ty,m,x,y,cut});
}
const budget = C[N].slice(0,14).reduce((s,c,i)=>s+(14-i)*c*2**i,0);
assert.equal(budget,70840520254);
const comps=Array.from({length:N+1},(_,n)=>{
  const a=[];
  for (let i=0;i<=n;i++) for(let j=0;j<=n-i;j++) a.push([i,j,n-i-j]);
  return a;
});
const multi=(a,b,c)=>C[a+b+c][a]*C[b+c][b];
const getSize=m=>m[0]+m[1]+m[2];
const cache=new Map();
function distributions(m) {
  const key=m.join(",");
  if(cache.has(key))return cache.get(key);
  const n=getSize(m), dedup=new Map();
  for (const h of comps[n]) {
    const f=new Float64Array(n+1);
    // Fixed tested-word symbol counts in columns, chosen centre symbols in rows.
    for (const a of comps[h[0]]) {
      if(a.some((x,i)=>x>m[i]))continue;
      for (const b of comps[h[1]]) {
        const c=m.map((t,i)=>t-a[i]-b[i]);
        if(c.some(x=>x<0))continue;
        f[a[0]+b[1]+c[2]]+=multi(...a)*multi(...b)*multi(...c);
      }
    }
    assert.equal(f.reduce((a,b)=>a+b,0),multi(...m));
    dedup.set(f.join(","),f);
  }
  const out=[...dedup.values()];
  cache.set(key,out);return out;
}
function conv(a,b){
  const f=new Float64Array(a.length+b.length-1);
  for(let i=0;i<a.length;i++) if(a[i]) for(let j=0;j<b.length;j++) if(b[j]) f[i+j]+=a[i]*b[j];
  return f;
}
function bound(d,mode) {
  const tails = new Float64Array(d[0].length+1);
  for(const a of d){
    let s=0;
    for(let i=a.length-1;i>=0;i--){s+=a[i];tails[i]=Math.max(tails[i],s);}
  }
  if(mode==="envelope") return tails.slice(0,-1).map((v,i)=>v-tails[i+1]);
  return tails;
}
const memo=new Map();
function verifyShape(m,ty){
  const shapes=m.filter(x=>getSize(x)>0).map(x=>x.slice().sort((a,b)=>a-b)).sort((a,b)=>a.join(",").localeCompare(b.join(",")));
  const key=ty+":"+shapes.map(t=>t.join(",")).join(";");
  if(memo.has(key))return memo.get(key);
  let cost=0;
  const total=shapes.map(x=>multi(...x)).reduce((a,b)=>a*b,1);
  const ds=shapes.map(distributions);
  if(ty==="envelope"){
    const d=ds.map(x=>bound(x,ty)).reduce((a,b)=>conv(a,b),Float64Array.of(1));
    for(let j=11;j<=24;j++)cost+=(j-10)*d[j];
  } else {
    assert.equal(ty,"exact");
    let d=[Float64Array.of(1)];
    for(const bank of ds){
      const m=new Map();
      for(const a of d)for(const b of bank){const c=conv(a,b);m.set(c.join(","),c);}
      d=[...m.values()];
    }
    const v=bound(d,ty);for(let j=11;j<=24;j++)cost+=v[j];
  }
  assert(Number.isSafeInteger(total)&&Number.isSafeInteger(cost));
  memo.set(key,[total,cost]);
  return [total,cost];
}
const T=8*9*10, idx=(u,v,w)=>(u*9+v)*10+w;
function base(p){
  let d=new Float64Array(T);d[0]=1;
  for(let b=0;b<5;b++) for(let t=0;t<p[b];t++){
    const f=new Float64Array(T);
    for(let u=0;u<8;u++)for(let v=0;v<9;v++)for(let w=0;w<10;w++){
      const s=d[idx(u,v,w)];
      if(!s)continue;
      for(let a=0;a<3;a++){
        const x=u+(a===TY[b][0]), y=v+(a===TY[b][1]), z=w+(a===TY[b][2]);
        if(x<8&&y<9&&z<10)f[idx(x,y,z)]+=s;
      }
    }
    d=f;
  }
  return d.reduce((a,b)=>a+b,0);
}
const mixedMemo=new Map();
function allWords(n){
  if(n===0)return [[]];
  const smaller=allWords(n-1), out=[];
  for(const w of smaller)for(let d=0;d<3;++d)out.push([d,...w]);
  return out;
}
function mixedEstimate(p,row){
  const small=[],smallCounts=[],big=[],m=[];
  for(let i=0;i<5;++i){
    const isSmall=row.cut>=32 ? Boolean((row.cut-32)>>i&1) : p[i]<=row.cut;
    if(!isSmall) { if(p[i]>0)big.push(i); }
    else if(p[i]>0) { smallCounts.push(p[i]); for(let j=0;j<p[i];j++)small.push(TY[i]); }
  }
  assert(0<small.length && small.length<=8);
  assert.equal(row.m.length,3*big.length);
  const cap=[7,8,9];
  big.forEach((j,i)=>{
    const x=row.m.slice(3*i,3*i+3);m.push(x);
    assert.equal(getSize(x),p[j]);
    assert(x.every(z=>Number.isInteger(z)&&z>=0));
    for(let k=0;k<3;++k)cap[k]-=x[TY[j][k]];
  });
  assert(cap.every(x=>x>=0));
  const key=JSON.stringify([row.ty,small,cap,m]);
  if(mixedMemo.has(key))return mixedMemo.get(key);
  const raw=allWords(small.length);
  const test=raw.filter(w=>cap.every((a,j)=>w.filter((d,i)=>d===small[i][j]).length<=a));
  function encode(x){return x.reduce((a,b,i)=>a | b<<(2*i),0);}
  const encodedTest=test.map(encode);
  let centerWords=[[]];
  for(const n of smallCounts){
    const groups=comps[n].map(x=>[...Array(x[0]).fill(0),...Array(x[1]).fill(1),...Array(x[2]).fill(2)]);
    centerWords=centerWords.flatMap(p=>groups.map(g=>[...p,...g]));
  }
  const pop=new Uint8Array(1<<(2*small.length));
  for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
  assert(test.length>0);
  const d=new Map();
  for(const w of centerWords){
    const shape=new Float64Array(small.length+1);
    const a=encode(w);
    for(const u of encodedTest){
      const v=a^u;
      shape[small.length-pop[(v|v>>1)&0x5555]]++;
    }
    d.set(shape.join(","),shape);
  }
  const ds=[[...d.values()],...m.map(distributions)];
  const total=test.length*m.map(x=>multi(...x)).reduce((a,b)=>a*b,1);
  let cost=0;
  if(row.ty==="envelope"){
    const x=ds.map(x=>bound(x,row.ty)).reduce((a,b)=>conv(a,b),Float64Array.of(1));
    for(let j=11;j<=24;j++)cost+=(j-10)*x[j];
  } else {
    assert.equal(row.ty,"exact");
    let list=[Float64Array.of(1)];
    for(const x of ds){
       const nd=new Map();
       for(const a of list)for(const b of x){const c=conv(a,b);nd.set(c.join(","),c);}
       list=[...nd.values()];
    }
    const t=bound(list,row.ty);for(let j=11;j<=24;j++)cost+=t[j];
  }
  assert(Number.isSafeInteger(total)&&Number.isSafeInteger(cost));
  mixedMemo.set(key,[total,cost]);return [total,cost];
}
let profiles=0,weight=0,exact=0,mixed=0;
function scan(p,n){
  if(p.length<4){
    for(let a=0;a<=n;a++)scan([...p,a],n-a);
    return;
  }
  p=[...p,n]; profiles++;
  const x=base(p), key=p.join(",");
  if(x>budget){assert(!triple.has(key));return;}
  const row=triple.get(key);
  assert(row,`Missing proof for ${key}, residue ${x}`);triple.delete(key);
  if(row.cut){
    const [total,cost]=mixedEstimate(p,row);
    assert.equal(total,row.x);assert.equal(cost,row.y);assert(total>cost);
    mixed++;return;
  }
  const m=Array.from({length:5},(_,i)=>row.m.slice(3*i,3*i+3));
  const match=[0,0,0];
  m.forEach((h,i)=>{
    assert.equal(getSize(h),p[i]);
    assert(h.every(x=>Number.isInteger(x)&&x>=0));
    for(let j=0;j<3;j++)match[j]+=h[TY[i][j]];
  });
  assert(match[0]<=7&&match[1]<=8&&match[2]<=9);
  const [total,cost]=verifyShape(m,row.ty);
  assert.equal(total,row.x);assert.equal(cost,row.y);assert(total>cost);
  if(row.ty==="envelope")weight++;else exact++;
}
scan([],24);
assert.equal(triple.size,0);
assert.equal(profiles,20475);
assert.equal(weight+exact+mixed,15794);
console.log(JSON.stringify({profiles,weight,exact,mixed,shapes:memo.size,mixedShapes:mixedMemo.size,budget}));
