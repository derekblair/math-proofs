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
function put(M,r,c,i,o,g,count,cap){
  if(g.reduce((s,a)=>s+a,0)+g.length-1>cap)return;
  const k=[bagkey(r),bagkey(c),i,o,bagkey(g)].join("/"),old=M.get(k);
  if(old)old.count+=count;
  else M.set(k,{r,comp:c,ins:i,outs:o,g,count});
}
const out=(R,f)=>{const a=new Map();for(const s of R.values())f(a,s);return a;};
function evaluateNice(T,H,n,cap=n) {
  let audit=0;
  function walk(a){
    const o=go(a);audit+=o.rows.size;return o;
  }
  function go(a) {
    if(a.kind==="leaf"){
      const rows=new Map();put(rows,[],[],0n,0n,[0],1n,cap);return {bag:[],rows};
    }
    const {bag,rows}=walk(a.child);
    if(a.kind==="add"){
      const b=[...bag,a.v];
      assert(!bag.includes(a.v));
      return {bag:b,rows:out(rows,(M,s)=>{
        const n=s.r.length,k=s.g.length-1,comp=[...s.comp,n];
        for(let c=0;c<k;c++)put(M,[...s.r,c],comp,s.ins,s.outs,s.g,s.count,cap);
        for(let c=0;c<=k;c++)for(let j=0;j<=s.g[c];j++){
          const gap=[...s.g.slice(0,c),j,s.g[c]-j,...s.g.slice(c+1)];
          put(M,[...s.r.map(x=>x+(x>=c)),c],comp,s.ins,s.outs,gap,s.count,cap);
        }
      })};
    }
    if(a.kind==="arc"){
      const [x,y]=H[a.edge],i=bag.indexOf(x),j=bag.indexOf(y);
      assert(i>=0&&j>=0);
      return {bag,rows:out(rows,(M,s)=>{
        if(s.r[i]<s.r[j])put(M,s.r,s.comp,s.ins,s.outs,s.g,s.count,cap);
        if(s.r[i]===s.r[j]&&!(s.ins&flag(j))&&!(s.outs&flag(i))){
          const comp=canonical(s.comp.map(v=>v===s.comp[j]?s.comp[i]:v));
          put(M,s.r,comp,s.ins|flag(j),s.outs|flag(i),s.g,s.count,cap);
        }
      })};
    }
    if(a.kind==="del"){
      const i=bag.indexOf(a.v);assert(i>=0);
      const cut=a=>a.filter((_,j)=>j!==i);
      const app=(z)=> (z& (flag(i)-1n)) | ((z>>1n)&~(flag(i)-1n));
      return {bag:cut(bag),rows:out(rows,(M,s)=>{
        const rank=s.r[i],ci=s.comp[i],r=cut(s.r),c=cut(s.comp),last=!r.includes(rank);
        if(!last&&!c.includes(ci))return;
        const g=last?[...s.g.slice(0,rank),s.g[rank]+1+s.g[rank+1],...s.g.slice(rank+2)]:s.g;
        put(M,last?r.map(x=>x-(x>rank)):r,canonical(c),app(s.ins),app(s.outs),g,s.count,cap);
      })};
    }
    if(a.kind==="join"){
      const b=walk(a.right);assert.deepEqual(bag,b.bag);
      const mat=new Map();
      for(const t of b.rows.values()){const k=bagkey(t.r);if(!mat.has(k))mat.set(k,[]);mat.get(k).push(t);}
      return {bag,rows:out(rows,(M,s)=>{
        for(const t of mat.get(bagkey(s.r))||[]){
          if((s.ins&t.ins)||(s.outs&t.outs))continue;
          assert(eq(t.r,s.r));
          const g=s.g.map((x,i)=>x+t.g[i]);
          const k=g.reduce((p,total,i)=>p*binom(total,s.g[i]),1n);
          put(M,s.r,union(s.comp,t.comp),s.ins|t.ins,s.outs|t.outs,g,k*s.count*t.count,cap);
        }
      })};
    }
    throw Error("bad nice node");
  }
  const {bag,rows}=walk(T);assert.deepEqual(bag,[]);
  let poly=[];
  for(const s of rows.values()){
    const e=n-s.g[0];assert(e>=0);poly[e]=(poly[e]||0n)+s.count;
  }
  poly=Array.from(poly,x=>x||0n);
  while(poly.length&&poly.at(-1)===0n)poly.pop();
  return {poly,audit};
}
function transform(p) {
  const h=Array(p.length).fill(0n);
  for(let j=0;j<p.length;j++)for(let k=0;k<=j;k++)
    h[k]+=p[j]*binom(j,k)*((j-k)%2?-1n:1n);
  return h;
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
let seed=0x9fa884e3;
const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m;};
let cases=0,joins=0,states=0;
function check(n,H,...arg){
  const T=decompose(n,H,...arg),got=evaluateNice(T,H,n);
  const actual=transform(got.poly),exp=brute(n,H);
  assert.deepEqual(actual,exp,{n,H,arg});
  assert.equal(got.poly.at(-1),exp.at(-1));
  const capped=evaluateNice(T,H,n,n-(exp.length-1));
  assert.equal(capped.poly.length,exp.length);
  assert.equal(capped.poly.at(-1),exp.at(-1));
  assert(capped.poly.slice(0,-1).every(x=>x===0n));
  cases++;states+=got.audit;joins+= +(arg.length>0);
}
for(let n=0;n<=5;n++){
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
for(let z=0;z<200;z++){
  const n=5+rnd(3),V=Array.from({length:n},(_,i)=>i),side=V.map(()=>rnd(4));
  const C=V.filter(x=>side[x]===0),L=V.filter(x=>side[x]===1),arcs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    if((!side[i]||!side[j]||(side[i]===1)===(side[j]===1))&&rnd(3)===0)arcs.push([i,j]);
  check(n,close(n,arcs),C,L);
}
const factorial=n=>{let a=1n;for(let i=1;i<=n;i++)a*=BigInt(i);return a;};
const fprod=g=>g.reduce((v,x)=>v*factorial(x),1n);
function packedTrials(){
  let validated=0;
  for(let z=0;z<100;z++){
    const K=2+rnd(7),q=1+rnd(3),B=2*K+1,scale=factorial(K);
    const code=g=>g.reduce((s,x,i)=>s+x*B**i,0);
    const make=()=>{
      const M=new Map();
      for(let j=0;j<15;j++){
        let rem=K,G=[];
        for(let i=0;i<q;i++){const a=rnd(rem+1);rem-=a;G.push(a);}
        M.set(code(G),{g:G,v:BigInt(1+rnd(263))});
      }
      return M;
    };
    const A=make(),D=make(),ref=new Map(),L=Math.max(A.size,D.size);
    const Cbound=BigInt(L)*((263n*scale)**2n),block=Cbound.toString(2).length+1,mask=(1n<<BigInt(block))-1n;
    function pack(M){
      let x=0n;
      for(const [i,{g,v}] of M){
        const den=fprod(g);assert.equal(scale%den,0n);
        x|=(v*scale/den)<<BigInt(i*block);
      }
      return x;
    }
    const packed=pack(A)*pack(D);
    for(const {g:a,v} of A.values())for(const {g:b,v:w} of D.values()){
      const g=a.map((p,i)=>p+b[i]),i=code(g),rate=g.reduce((s,y,j)=>s*binom(y,a[j]),1n);
      ref.set(i,{g,m:(ref.get(i)?.m||0n)+rate*v*w});
    }
    for(const [i,{g,m}] of ref){
      const raw=(packed>>BigInt(i*block))&mask,scaled=raw*fprod(g);
      assert.equal(scaled%(scale*scale),0n);
      assert.equal(scaled/(scale*scale),m);validated++;
    }
  }
  return validated;
}
console.log({cases,joins,states,packedTrials:100,packedCoefficients:packedTrials()});
