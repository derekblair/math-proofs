'use strict';
console.log((() => {
const assert=(p,m)=>{if(!p)throw Error(m)};
const pc=x=>{let t=0;for(;x;x&=x-1)t++;return t;};
let cases=0,flats=0,signatures=0,rankChecks=0,example;
function test(P) {
 const n=P.length,H=[];
 for(let i=0;i<n;i++)for(let j=i+2;j<n;j++)if(!(P[j]>>i&1))H.push([i,j]);
 const m=H.length,rows=[];
 function order(S,O) {
  if(O.length===n){const r=[];O.forEach((v,i)=>r[v]=i);rows.push(H.reduce((z,[a,b],i)=>z|(+(r[a]>r[b])<<i),0));return;}
  for(let i=0;i<n;i++)if(!(S>>i&1)&&!(P[i]&~S))order(S|1<<i,O.concat(i));
 }
 order(0,[]);const W=[...new Set(rows)],F=new Map();
 for(let mask=0;mask<1<<m;mask++){
  const root=[...Array(n).keys()],get=i=>root[i]===i?i:root[i]=get(root[i]);
  H.forEach(([u,v],i)=>{if(mask>>i&1)root[get(v)]=get(u);});
  const labels=[],norm=new Map();
  root.forEach((_,i)=>{const x=get(i);if(!norm.has(x))norm.set(x,norm.size);labels.push(norm.get(x));});
  const k=labels.join(",");
  if(F.has(k))continue;
  let G=Array(norm.size).fill(0);
  for(let v=0;v<n;v++)for(let u=0;u<n;u++)if(P[v]>>u&1)G[labels[v]]|=1<<labels[u];
  let S=0;for(let t=0;t<G.length;t++)for(let i=0;i<G.length;i++)if(!(G[i]&~S))S|=1<<i;
  if(S!==(1<<G.length)-1)continue;
  F.set(k,{labels,d:n-norm.size,mu:0});
 }
 const Fs=[...F.values()].sort((a,b)=>a.d-b.d),dims=Array(n).fill(0);
 const refine=(a,b)=>a.every((v,i)=>a.every((w,j)=>v!==w||b[i]===b[j]));
 for(let i=0;i<Fs.length;i++){let Q=Fs[i];Q.mu=i===0?1:-Fs.slice(0,i).reduce((z,T)=>z+(refine(T.labels,Q.labels)?T.mu:0),0);dims[Q.d]+=Math.abs(Q.mu);}
 assert(dims.reduce((a,b)=>a+b,0)===W.length,'chambers/flat totals');
 const asks=[...Array(1<<m).keys()].sort((a,b)=>pc(a)-pc(b));
 for(const prime of [1000003,1000033]){
  const R=new Map(),cumulative=Array(n).fill(0);
  const pow=(a,b)=>{let z=1;for(;b;b>>=1,a=a*a%prime)if(b&1)z=z*a%prime;return z;};
  for(const mask of asks){
   const V=W.map(w=>+( (w&mask)===mask ));
   for(let j=0;j<V.length;j++)if(V[j]){
    if(R.has(j)){const Q=R.get(j),c=V[j];for(let k=j;k<V.length;k++)V[k]=(V[k]-c*Q[k]+prime*prime)%prime;}
    else {const z=pow(V[j],prime-2);for(let k=j;k<V.length;k++)V[k]=V[k]*z%prime;R.set(j,V);cumulative[pc(mask)]++;break;}
   }
  }
  for(let j=0;j<n;j++){assert(cumulative[j]===dims[j],'Hilbert dimension');rankChecks++;}
 }
 if(P.join(",")==="0,0,0,0,1,3")example={P,H,dims,signatures:W.length};
 cases++;flats+=Fs.length;signatures+=W.length;
}
for(let n=2;n<=5;n++){
 const E=[];for(let b=1;b<n;b++)for(let a=0;a<b;a++)E.push([a,b]);
 for(let m=0;m<1<<E.length;m++){
  const P=Array(n).fill(0);E.forEach(([a,b],i)=>{if(m>>i&1)P[b]|=1<<a;});
  if(P.some((x,i)=>P.some((y,j)=>(x>>j&1)&&(y&~x))))continue;
  test(P);
 }
}
let seed=0xb6815247;const rng=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m};
for(let k=0;k<22;k++){const P=Array(6).fill(0);for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(rng(4)===0)P[i]|=1<<j|P[j];test(P);}
test([0,0,0,0,1,3]);test([0,0,0,0,0,0]);
return {cases,flats,signatures,rankChecks,example};
})());
