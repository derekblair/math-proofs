"use strict";
const fs = require("node:fs");
const assert = require("node:assert/strict");
const N = 21;
const TY = [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[0,1,2]];
const C = Array.from({length:N+1},() => Array(N+1).fill(0));
for (let n=0;n<=N;n++) {
  C[n][0]=C[n][n]=1;
  for(let i=1;i<n;i++) C[n][i]=C[n-1][i-1]+C[n-1][i];
}
const triple=new Map();
const plain=new Map();
const literalTail=C[N].slice(0,8).reduce((s,c,i)=>s+(8-i)*c*2**i,0);
assert.equal(literalTail,24224718);
for(const path of process.argv.slice(3)){
 for(const line of fs.readFileSync(path,"utf8").trim().split("\n")){
  const row=line.split(" ");
  if(line.startsWith("checked"))continue;
  assert.equal(row.length,14);
  assert.equal(row[11],"special");assert.equal(row[12],"reps");
  const x=row.slice(0,11).map(Number);
  const p=x.slice(0,5).join(",");
  assert(!plain.has(p));
  assert.equal(x[10],x[5]-x.slice(6,10).reduce((a,b)=>a+b,0));
  assert(x[10]>literalTail);
  plain.set(p,x[5]);
 }
}
for (const line of fs.readFileSync(process.argv[2]||"H21-CERT.tsv","utf8").trim().split("\n")) {
  const aa=line.split("\t");
  const p=aa[0].split(",").map(Number);
  const ty=aa[1], m=aa[2].split(",").map(Number), x=Number(aa[3]), y=Number(aa[4]);
  assert.equal(p.length,5);
  assert.equal(m.length,15);
  assert(!triple.has(p.join(",")));
  triple.set(p.join(","),{ty,m,x,y});
}
const budget = C[N].slice(0,12).reduce((s,c,i)=>s+(12-i)*c*2**i,0);
assert.equal(budget,2205260442);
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
    for(let j=10;j<=21;j++)cost+=(j-9)*d[j];
  } else {
    assert.equal(ty,"exact");
    let d=[Float64Array.of(1)];
    for(const bank of ds){
      const m=new Map();
      for(const a of d)for(const b of bank){const c=conv(a,b);m.set(c.join(","),c);}
      d=[...m.values()];
    }
    const v=bound(d,ty);for(let j=10;j<=21;j++)cost+=v[j];
  }
  assert(Number.isSafeInteger(total)&&Number.isSafeInteger(cost));
  memo.set(key,[total,cost]);
  return [total,cost];
}
const T=7*8*9, idx=(u,v,w)=>(u*8+v)*9+w;
function base(p){
  let d=new Float64Array(T);d[0]=1;
  for(let b=0;b<5;b++) for(let t=0;t<p[b];t++){
    const f=new Float64Array(T);
    for(let u=0;u<7;u++)for(let v=0;v<8;v++)for(let w=0;w<9;w++){
      const s=d[idx(u,v,w)];
      if(!s)continue;
      for(let a=0;a<3;a++){
        const x=u+(a===TY[b][0]), y=v+(a===TY[b][1]), z=w+(a===TY[b][2]);
        if(x<7&&y<8&&z<9)f[idx(x,y,z)]+=s;
      }
    }
    d=f;
  }
  return d.reduce((a,b)=>a+b,0);
}
let profiles=0,weight=0,exact=0,literal=0;
const partial=process.env.PARTIAL==="1";
function scan(p,n){
  if(p.length<4){
    for(let a=0;a<=n;a++)scan([...p,a],n-a);
    return;
  }
  p=[...p,n]; profiles++;
  const x=base(p), key=p.join(",");
  if(x>budget){assert(!triple.has(key));return;}
  if(plain.has(key)){assert(!triple.has(key));assert.equal(x,plain.get(key));plain.delete(key);literal++;return;}
  const row=triple.get(key);
  if(partial&&!row)return;
  assert(row,`Missing proof for ${key}, residue ${x}`);triple.delete(key);
  const m=Array.from({length:5},(_,i)=>row.m.slice(3*i,3*i+3));
  const match=[0,0,0];
  m.forEach((h,i)=>{
    assert.equal(getSize(h),p[i]);
    assert(h.every(x=>Number.isInteger(x)&&x>=0));
    for(let j=0;j<3;j++)match[j]+=h[TY[i][j]];
  });
  assert(match[0]<=6&&match[1]<=7&&match[2]<=8);
  const [total,cost]=verifyShape(m,row.ty);
  assert.equal(total,row.x);assert.equal(cost,row.y);assert(total>cost);
  if(row.ty==="envelope")weight++;else exact++;
}
scan([],21);
assert.equal(triple.size,0);
assert.equal(profiles,12650);
assert.equal(plain.size,0);
if(!partial)assert.equal(weight+exact+literal,6437);
console.log(JSON.stringify({profiles,weight,exact,literal,shapes:memo.size,budget,partial}));
