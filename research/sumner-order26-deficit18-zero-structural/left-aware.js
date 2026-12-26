
const D=8, neg=require("./neg-refine.js");
const M=16,R=[0n,1n], W=[1n];
function E(A,L){
 const X=[1n];
 for(let j=1;j<=L;j++){
  let t=0n;
  for(let k=1;k<=j;k++){
   let s=0n;
   for(let b=1;b<=k;b++)if(k%b===0)s+=BigInt(b)*(A[b]||0n);
   t+=s*X[j-k];
  }
  if(t%BigInt(j))throw Error("Euler");
  X[j]=t/BigInt(j);
 }
 return X;
}
for(let b=2;b<=16;b++)R[b]=E(R.map(x=>2n*x),b-1)[b-1];
const O=E(R,M);
function choose(n,k){let z=1n;for(let i=1;i<=k;i++)z=z*(n+BigInt(i)-1n)/BigInt(i);return z;}
function cap(b,L){
 if(b<=2)return b;
 if(L===2)return b+Number([3,5,7].includes(b));
 if(L===3&&b>=5)return b+1;
 const u=b===16?31:2*b-2;
 return Math.min(u,Math.floor(1.5*(b+L)-2));
}
const Ct=Array.from({length:17},()=>[]);
let id=0;const singleton={id:id++,b:1,l:1,s:0,w:1n,profiles:[{L:[],negative:1n}]};
Ct[1]=[singleton];
const negative=Array.from({length:17},()=>new Map());
negative[0].set("0,0",1n);
function add(map,key,value){map.set(key,(map.get(key)||0n)+value);}
function record(T){
 for(let h=M;h>=T.b;h--)for(let k=1;k*T.b<=h;k++){
  for(const [key,z] of negative[h-k*T.b]){
   const [l,q]=key.split(",").map(Number);
   add(negative[h],l+k*T.l+","+Math.min(2,q+k),z*choose(T.w,k));
  }
 }
}
record(singleton);
function multi(m,pool,accept){
 function f(rem,start,L,n,leaves,w){
  if(!rem){accept(L,n,leaves,w);return;}
  for(let j=start;j<pool.length;j++){
   const x=pool[j];if(x.b>rem)break;
   for(let k=1;k*x.b<=rem;k++){
    L.push([x,k]);f(rem-k*x.b,j+1,L,n+k,leaves+x.l*k,w*choose(x.w,k));L.pop();
   }
  }
 }
 f(m,0,[],0,0,1n);
}
const profileNumbers=[];
for(let b=2;b<=16;b++){
 const groups=new Map(), pool=Ct.slice(1,b).flat();
 for(let t=0;t<b;t++)multi(t,pool,(L,n,l,w)=>{
  for(const [key,z] of negative[b-1-t]){
   const [other,degree]=key.split(",").map(Number), count=n+degree, leaves=l+other;
   const s=cap(b,leaves+Number(count===1))-b;
   const k=leaves+","+s;
   if(!groups.has(k))groups.set(k,{id:id++,b,l:leaves,s,w:0n,profiles:[]});
   const g=groups.get(k);g.w+=w*z;
   g.profiles.push({L:L.slice(),negative:z});
  }
 });
 Ct[b]=[...groups.values()];
 const count=Ct[b].reduce((a,g)=>a+g.w,0n), all=Ct[b].reduce((a,g)=>a+g.profiles.length,0);
 if(count!==R[b])throw Error("Rooted type count mismatch "+b);
 for(const g of Ct[b])record(g);
 profileNumbers.push([b,Ct[b].length,all]);
 if(typeof report==="function"&&b%2===0)report({b,types:Ct[b].length,all});
}
function queue(J,N){
 let P=0;
 for(const [b,z] of J.slice().sort((a,b)=>b[1]-a[1])){
  P+=b;if(2*P+z>2*N)return false;
 }
 return true;
}
function jobs(L,depth){
 return L.flatMap(([T,k])=>Array.from({length:k},()=>[T.b,2*T.s-depth]));
}
const rightNorm=J=>J.map(([b,z])=>100*b+z).sort((a,b)=>a-b).join(",");
const memo=new Map();
function leftJobs(T,p,d,L0){
 const m=T.b-1-p.L.reduce((a,[t,k])=>a+t.b*k,0);
 const ell=T.l-p.L.reduce((a,[t,k])=>a+t.l*k,0);
 if(m<0||ell<0)throw Error("negative hidden mass or leaves");
 return m?[...L0,[m,2*neg(m,ell)+d]]:L0;
}
function sideOK(J,L){return queue(J,J.reduce((a,v)=>a+v[0],0))&&queue(L,L.reduce((a,v)=>a+v[0],0));}
const baseL=[[D,0]];
function noArm(T,d,R0,L0){
 const key=T.id+"/"+d+"/"+rightNorm(R0)+"/left="+rightNorm(L0);
 if(memo.has(key))return memo.get(key);
 let off=0n;
 for(const p of T.profiles){
  const J=[...R0,...jobs(p.L,d)];
  const L=leftJobs(T,p,d,L0);if(sideOK(J,L))continue;
  let z=p.negative,index=R0.length;
  for(const [q,k] of p.L){
   const child=noArm(q,d+1,[...J.slice(0,index),...J.slice(index+1)],L);
   z*=choose(child,k);
   if(z===0n)break;
   index+=k;
  }
  off+=z;
 }
 if(off>T.w)throw Error("Profile count exceeds roster");
 memo.set(key,off);return off;
}
const fs=require("node:fs"), assert=require("node:assert/strict");
const G=require("./group-scout-refined.js");
const fd=fs.openSync(process.argv[2]||"SOLE.ndjson","w");
const switchSolver=Number(process.argv[3]||0);
const leaf={b:1,l:1,d:0,pos:[]};
const pack=({b,l,d,pos})=>[b,l,d,pos.map(pack)];
const memoG=new Map();
function grouped(T,d,R0,L0){
 const cache=T.id+"/"+d+"/"+rightNorm(R0)+"/left="+rightNorm(L0);
 if(memoG.has(cache))return memoG.get(cache);
 const out=new Map(),need=noArm(T,d,R0,L0);
 if(need)for(const p of T.profiles){
  const J=[...R0,...jobs(p.L,d)];
  const L=leftJobs(T,p,d,L0);if(sideOK(J,L))continue;
  let index=R0.length;const factors=[];
  for(const [q,k] of p.L){
   const sub=grouped(q,d+1,[...J.slice(0,index),...J.slice(index+1)],L);
   factors.push([sub,k]);if(!sub.length)break;index+=k;
  }
  if(factors.some(([s])=>!s.length))continue;
  const collection=[];
  function multiset(t,start,r,w,next){
   if(!r){next(w);return;}
   for(let i=start;i<t.length;i++)for(let k=1;k<=r;k++){
    for(let j=0;j<k;j++)collection.push(t[i].node);
    multiset(t,i+1,r-k,w*choose(t[i].weight,k),next);
    collection.length-=k;
   }
  }
  function prod(i,w){
   if(i<factors.length){
    const [t,k]=factors[i];multiset(t,0,k,w,z=>prod(i+1,z));return;
   }
   const pos=collection.slice().sort((a,b)=>a.key.localeCompare(b.key));
   const key=JSON.stringify([T.b,T.l,T.s,pos.map(x=>x.key)]);
   const prev=out.get(key);
   if(prev)prev.weight+=w*p.negative;
   else out.set(key,{node:{b:T.b,l:T.l,d:T.s,pos,key},weight:w*p.negative});
  }
  prod(0,1n);
 }
 const V=[...out.values()];assert.equal(V.reduce((a,b)=>a+b.weight,0n),need);
 memoG.set(cache,V);
 return V;
}
const reserve=[[1,0]], stat={}, blocked=new Set();
const G7=require("./group-7.js");const width=Math.max(0,Number(process.argv[3]||0));
const all=Ct.slice(1,17).flat();
let frames=0n, passed=0n, miss=0n;
multi(16,all,(L,n,l,raw)=>{
 const shape=L.flatMap(([g,k])=>Array(k).fill(g.b)).join("+");
 if(blocked.has(shape))return;
 const J=[...reserve,...jobs(L,0)];
 if(queue(J,17))return;
 const bins=[];let j=1,E=1n;
 for(const [t,k] of L){
  const R=[...J.slice(0,j),...J.slice(j+1)];
  const w=noArm(t,1,R,baseL);E*=choose(w,k);
  if(!w)return;
  bins.push([grouped(t,1,R,baseL),k]);j+=k;
 }
 let t=stat[shape]??={weight:0n,n:0,open:0,mw:0n,checks:0,closed:{}}; stat[shape]=t;
 let roster=[],seen=0n;
 function extend(k,w){
   if(k<bins.length){const [V,count]=bins[k];forBin(V,count,0,w,z=>extend(k+1,z));return;}
   seen+=w;frames++;t.n++;let res=null;
   if(width) for(let h=3;h<=width&&!res;h++)res=(h<7?G:G7).run([leaf,...roster],h);
   const h=res?.h??0;t.closed[h]=(t.closed[h]??0n)+w;
   if(res){passed+=w;t.checks+=res.models;}
   else{t.open++;t.mw+=w;miss+=w;fs.writeSync(fd,JSON.stringify({sh:shape,p:roster.map(pack),w:String(w)})+"\n");}
 }
 function forBin(V,k,i,w,more){
  if(!k){more(w);return}
  for(let j=i;j<V.length;j++){
   const {node,weight}=V[j];
   for(let t=1;t<=k;t++){
    for(let i=0;i<t;i++)roster.push(node);
    forBin(V,k-t,j+1,w*choose(weight,t),more);
    roster.length-=t;
   }
  }
 }
 extend(0,1n);assert.equal(seen,E,shape);t.weight+=E;
});
assert.equal(Object.values(stat).reduce((a,x)=>a+x.weight,0n),passed+miss);
console.log(JSON.stringify({frames,passed,miss,stat},(_,x)=>typeof x==="bigint"?String(x):x));
