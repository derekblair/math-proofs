"use strict";
const assert=require("node:assert/strict");
const flag=i=>1n<<BigInt(i), eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const binom=(n,k)=>{let x=1n; for(let i=1;i<=Math.min(k,n-k);i++)x=x*BigInt(n+1-i)/BigInt(i);return x;};
const bagkey=r=>r.join(",");
const canonical=a=>{const m=new Map();return a.map((p,i)=>{if(!m.has(p))m.set(p,i);return m.get(p);});};
function union(a,b){
  const p=a.map((_,i)=>i),root=i=>p[i]===i?i:root(p[i]);
  for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)if(a[i]===a[j]||b[i]===b[j])p[root(i)]=root(j);
  return canonical(p.map((_,i)=>root(i)));
}
function adds(a,b){
  const out=a.slice();
  for(let i=0;i<b.length;i++)out[i]=(out[i]||0n)+b[i];
  return out;
}
function times(a,b,c){
  const out=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]+=c*a[i]*b[j];
  return out;
}
function evalRanks(T,H,p,topOnly=false){
  const add=(M,r,ins,outs,opt,count,poly)=>{
    const k=[bagkey(r),ins,outs].join("/"),old=M.get(k);
    if(!old){M.set(k,{r,ins,outs,opt,count,poly:topOnly?null:poly.slice()});return;}
    if(opt>old.opt){old.opt=opt;old.count=count;}
    else if(opt===old.opt)old.count+=count;
    if(!topOnly)old.poly=adds(old.poly,poly);
  };
  let audited=0;
  function go(a){
    if(a.kind==="leaf"){
      const rows=new Map();add(rows,[],0n,0n,0,1n,[1n]);return {bag:[],rows};
    }
    const {bag,rows}=go(a.child),M=new Map();
    if(a.kind==="add"){
      for(const s of rows.values())for(let i=0;i<p;i++)add(M,[...s.r,i],s.ins,s.outs,s.opt,s.count,s.poly);
      audited+=M.size;return {bag:[...bag,a.v],rows:M};
    }
    if(a.kind==="arc"){
      const [a0,a1]=H[a.edge],i=bag.indexOf(a0),j=bag.indexOf(a1);
      assert(i>=0&&j>=0);
      for(const s of rows.values()){
        if(s.r[i]<s.r[j])add(M,s.r,s.ins,s.outs,s.opt,s.count,s.poly);
        if(s.r[i]===s.r[j]&&!(s.ins&flag(j))&&!(s.outs&flag(i)))
          add(M,s.r,s.ins|flag(j),s.outs|flag(i),s.opt+1,s.count,topOnly?null:[0n,...s.poly]);
      }
      audited+=M.size;return {bag,rows:M};
    }
    if(a.kind==="del"){
      const i=bag.indexOf(a.v);assert(i>=0);
      const cut=a=>a.filter((_,j)=>i!==j);
      const app=(z)=> (z& (flag(i)-1n)) | ((z>>1n)&~(flag(i)-1n));
      for(const s of rows.values())add(M,cut(s.r),app(s.ins),app(s.outs),s.opt,s.count,s.poly);
      audited+=M.size;return {bag:cut(bag),rows:M};
    }
    if(a.kind==="join"){
      const right=go(a.right);assert.deepEqual(right.bag,bag);
      const cache=new Map();
      for(const t of right.rows.values()){
        const key=bagkey(t.r);if(!cache.has(key))cache.set(key,[]);cache.get(key).push(t);
      }
      for(const s of rows.values())for(const t of cache.get(bagkey(s.r))||[]){
        if((s.ins&t.ins)||(s.outs&t.outs))continue;
        add(M,s.r,s.ins|t.ins,s.outs|t.outs,s.opt+t.opt,s.count*t.count,topOnly?null:times(s.poly,t.poly,1n));
      }
      audited+=M.size;return {bag,rows:M};
    }
    throw Error("bad nice node");
  }
  const {bag,rows}=go(T);assert.deepEqual(bag,[]);assert(rows.size<=1);
  const row=rows.values().next().value;
  return {opt:row?.opt??-1,count:row?.count??0n,poly:row?.poly??[],audited};
}
function signedDifference(q,get){
  let x=0n;for(let p=0;p<=q;p++)x+=binom(q,p)*((q-p)%2?-1n:1n)*get(p);return x;
}
function optimumRanks(T,H,n){
  const rows=[];
  for(let p=0;p<=n;p++){
    const r=evalRanks(T,H,p,true);rows.push(r);
    if(r.opt>=n-p){
      const s=n-p;assert.equal(r.opt,s);
      return {K:p,count:signedDifference(p,j=>rows[j].opt===s?rows[j].count:0n),
        audited:rows.reduce((a,x)=>a+x.audited,0)};
    }
  }
  throw Error("no optimum");
}
function histogramRanks(T,H,n){
  const rows=Array.from({length:n+1},(_,p)=>evalRanks(T,H,p));
  const f=Array.from({length:n+1},(_,s)=>signedDifference(n-s,p=>rows[p].poly[s]||0n));
  while(f.length&&f.at(-1)===0n)f.pop();
  const out=Array(f.length).fill(0n);
  for(let s=0;s<f.length;s++)for(let j=0;j<=s;j++)out[j]+=f[s]*binom(s,j)*((s-j)%2?-1n:1n);
  return {out,audited:rows.reduce((a,x)=>a+x.audited,0)};
}
function decompose(n,H,separator,left) {
  const linear=(verts,edges,keep)=>{
    let tree={kind:"leaf"};
    for(const v of verts)tree={kind:"add",v,child:tree};
    for(const edge of edges)tree={kind:"arc",edge,child:tree};
    for(const v of verts.slice(keep.length).reverse())tree={kind:"del",v,child:tree};
    return tree;
  };
  const V=Array.from({length:n},(_,i)=>i);
  if(!separator)return linear(V,H.map((_,i)=>i),[]);
  const C=new Set(separator),L=new Set(left),right=V.filter(x=>!C.has(x)&&!L.has(x));
  const RR=new Set(right), le=[],re=[],sh=[];
  H.forEach(([u,v],i)=>{
    const l=L.has(u)||L.has(v),r=RR.has(u)||RR.has(v);assert(!(l&&r));
    (l?le:r?re:sh).push(i);
  });
  let t={kind:"join",child:linear([...separator,...left],le,separator),
    right:linear([...separator,...right],re,separator)};
  for(const edge of sh)t={kind:"arc",edge,child:t};
  for(const v of separator.slice().reverse())t={kind:"del",v,child:t};
  return t;
}
function close(n,arc){
  const r=Array.from({length:n},()=>Array(n).fill(false));
  for(const [u,v] of arc)r[u][v]=true;
  for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)r[i][j] ||= r[i][k]&&r[k][j];
  return r.flatMap((R,u)=>R.flatMap((a,v)=>a&&!R.some((b,w)=>b&&r[w][v])?[[u,v]]:[]));
}

function brute(n,H){
  const V=Array.from({length:n},(_,i)=>i),pred=Array(n).fill(0),up=Array(n).fill(0), h=[];
  for(const [i,j] of H){pred[j]|=1<<i;up[i]|=1<<j;}
  function f(mask,last,c){
    if(mask===(1<<n)-1){h[c]=(h[c]||0n)+1n;return;}
    for(const v of V)if(!(mask>>v&1)&&!(pred[v]&~mask))f(mask|(1<<v),v,c+(last<0?0:up[last]>>v&1));
  }
  f(0,-1,0);return Array.from(h,x=>x||0n);
}

let seed=0xbe0ba571;
const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m;};
let cases=0,joins=0,states=0;
function check(n,H,...arg){
  const T=decompose(n,H,...arg),expected=brute(n,H);
  const h=histogramRanks(T,H,n),opt=optimumRanks(T,H,n);
  assert.deepEqual(h.out,expected,{n,H,arg});
  assert.equal(opt.K,n-(expected.length-1));
  assert.equal(opt.count,expected.at(-1));
  cases++;joins+=+(arg.length>0);states+=h.audited+opt.audited;
}
for(let n=0;n<=4;n++){
  const pairs=[];
  for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)pairs.push([x,y]);
  const seen=new Set();
  for(let z=0;z<1<<pairs.length;z++){
    const H=close(n,pairs.filter((_,j)=>z>>j&1)),key=JSON.stringify(H);
    if(seen.has(key))continue;seen.add(key);check(n,H);
    const p=pairs.find(([x,y])=>!H.some(([a,b])=>x===a&&y===b));
    if(p)check(n,H,Array.from({length:n},(_,i)=>i).filter(i=>!p.includes(i)),[p[0]]);
  }
}
for(let z=0;z<85;z++){
  const n=5+rnd(3),V=Array.from({length:n},(_,i)=>i),side=V.map(()=>rnd(4));
  const C=V.filter(x=>side[x]===0),L=V.filter(x=>side[x]===1),arcs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    if((!side[i]||!side[j]||(side[i]===1)===(side[j]===1))&&rnd(3)===0)arcs.push([i,j]);
  check(n,close(n,arcs),C,L);
}
console.log({cases,joins,states});
