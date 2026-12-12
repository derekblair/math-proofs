'use strict';
const assert=require("node:assert/strict");
let seed=965102;const rn=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;},ar=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const stat={ferrers:0,fixtures:0,sites:0,termsBefore:0,termsAfter:0,constant:0,flipped:0,analyticQueries:0};
const cmp=(a,b)=>a<b?-1:a>b?1:0;
function lb(A,x){let l=0,r=A.length;while(l<r){const m=(l+r)>>1;if(A[m]<x)l=m+1;else r=m;}return l;}
function ub(A,x){let l=0,r=A.length;while(l<r){const m=(l+r)>>1;if(A[m]<=x)l=m+1;else r=m;}return l;}
const key=m=>m.join(",");
function margins(a,b){
 const A=a.slice().sort(cmp),B=b.slice().sort(cmp);
 return [...a.map(x=>ub(B,x)),...b.map(y=>a.length-lb(A,y))];
}
function normalize(a,b){
 const all=[...new Set([...a,...b])].sort(cmp),ord=new Map(all.map((x,i)=>[x,i]));
 return [a.map(x=>ord.get(x)),b.map(y=>ord.get(y))];
}
function canonical(gates){
 const dict=new Map();let off=0n;
 for(const [a,b,w] of gates){
  const [u,v]=normalize(a,b),m=margins(u,v),n=u.length,p=v.length;
  if(m.slice(0,n).every(x=>x===0)){stat.constant++;continue;}
  if(m.slice(0,n).every(x=>x===p)){off+=w;stat.constant++;continue;}
  const mk=key(m),ck=key(m.map((x,i)=>(i<n?p:n)-x)),flip=ck<mk;
  if(flip){off+=w;stat.flipped++;}
  const k=flip?ck:mk,r=dict.get(k);
  if(r)r[2]+=flip?-w:w;
  else dict.set(k,flip?[u.map(x=>-x-1),v.map(y=>-y),-w]:[u,v,w]);
 }
 return [off,[...dict.values()].filter(g=>g[2]!==0n)];
}
function verify(gates){
 const [off,G]=canonical(gates),[a,b]=gates[0];stat.termsBefore+=gates.length;stat.termsAfter+=G.length;
 const val=(g,x,y)=>g.reduce((z,[u,v,w])=>z+(u[x]>=v[y]?w:0n),0n);
 for(let x=0;x<a.length;x++)for(let y=0;y<b.length;y++){
  assert.equal(val(gates,x,y),off+val(G,x,y));stat.sites++;
 }
 const all=G.map(([a,b])=>margins(a,b).slice(a.length));if(all.length){
  const compare=(x,y)=>{for(const a of all)if(a[x]!==a[y])return cmp(a[x],a[y]);return x-y;};
  const ord=ar(b.length,i=>i).sort(compare),ok=all.every(c=>ord.every((y,i)=>i===0||c[ord[i-1]]<=c[y]));
  if(ok)for(let x=0;x<a.length;x++){
   const delta=new Map([[0,off],[b.length,0n]]);
   for(let j=0;j<G.length;j++){
    const [u,v,w]=G[j];
    // The row-true suffix length itself is a valid direct breakpoint.
    const k0=b.length-ub(v.slice().sort(cmp),u[x]);
    assert(ord.every((y,i)=>(u[x]>=v[y])===(i>=k0)));
    delta.set(k0,(delta.get(k0)??0n)+w);
   }
   const T=[...delta.entries()].sort((a,b)=>a[0]-b[0]);let score=0n,on=0;
   for(let i=0;i<T.length-1;i++){score+=T[i][1];if(score>=0n)on+=T[i+1][0]-T[i][0];}
   assert.equal(on,ar(b.length,y=>val(gates,x,y)>=0n?1:0).reduce((s,x)=>s+x,0));stat.analyticQueries++;
  }
 }
 stat.fixtures++;
}
for(let mask=0;mask<512;mask++){
 const g=ar(3,i=>mask>>(3*i)&7);
 if(g.some(x=>g.some(y=>(x&~y)&&(y&~x))))continue;
 const rows=g.map(x=>ar(3,k=>(x>>k)&1).reduce((a,b)=>a+b,0)),cols=ar(3,j=>g.reduce((s,x)=>s+(x>>j&1),0));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  const k=g.map((_,t)=>t).sort((p,q)=>rows[p]-rows[q]||p-q).indexOf(i);
  assert.equal((g[i]>>j)&1,Number(k>=3-cols[j]));
 }
 stat.ferrers++;
}
for(let t=0;t<100;t++){
 const n=4+rn(13),m=4+rn(13),G=[];
 for(let j=0;j<4+rn(8);j++){
  const C=1n<<BigInt(5+rn(350)),a=ar(n,()=>C*BigInt(rn(9)-4)),b=ar(m,()=>C*BigInt(rn(9)-4)),w=BigInt(rn(13)-6);
  G.push([a,b,w]);
  if(rn(2))G.push([a.map(x=>x*3n+7n),b.map(x=>x*3n+7n),-w]);
  if(rn(2))G.push([a.map(x=>-x-1n),b.map(x=>-x),w]);
 }
 verify(G);
}
for(let t=0;t<45;t++){
 const n=2+rn(12),m=2+rn(12),G=ar(4+rn(9),()=>{
  const c=1n<<BigInt(rn(300)),a=ar(n,()=>BigInt(rn(17)-8)*c),b=ar(m,i=>BigInt(i-(m>>1))*c);
  return [a,b,BigInt(rn(13)-6)];});
 verify(G);
}
console.log(stat);
