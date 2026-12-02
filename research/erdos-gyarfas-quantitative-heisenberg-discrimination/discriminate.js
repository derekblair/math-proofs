"use strict";
const assert=require("node:assert/strict");
const list=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function discriminate(d,p,words) {
 assert(Number.isSafeInteger(p)&&p>=3&&p<2**25);
 for(let d=2;d*d<=p;d++)assert.notEqual(p%d,0);
 const mod=x=>(x%p+p)%p, inv=x=>{let y=1,a=mod(x),k=p-2;assert(a);while(k){if(k%2)y=mod(y*a);a=mod(a*a);k=Math.floor(k/2);}return y;};
 const zero=v=>v.every(a=>!a), dot=(a,b)=>a.reduce((s,x,i)=>mod(s+x*b[i]),0), Z=0n,P=BigInt(p);
 const plan=words.map(({x,z})=>{
  assert.equal(x.length,d);assert.equal(z.length,d*(d-1)/2);
  const isCentral=zero(x);
  if(!isCentral){assert(x.some(a=>mod(a)!==0));return {isCentral,cols:x.map(a=>[mod(a)]),curr:[0]};}
  assert(z.some(a=>mod(a)!==0));
  const cols=list(d,()=>list(d,()=>0));let k=0;
  for(let i=0;i<d;i++)for(let j=0;j<i;j++){const a=mod(z[k++]);cols[i][j]=a;cols[j][i]=mod(-a);}
  return {isCentral,cols,curr:list(d,()=>0)};
 });
 const k2=plan.filter(x=>x.isCentral).length,k1=plan.length-k2;
 assert(BigInt(k1)+BigInt(k2)*(P+1n)<P*P,"insufficient prime for first-moment bound");
 function span(cols){
  const B=[];
  function reduce(w){
   let v=w.slice();
   for(const [i,r] of B){const a=v[i];if(a)v=v.map((c,j)=>mod(c-a*r[j]));}
   return v;
  }
  for(const col of cols){const v=reduce(col),i=v.findIndex(a=>a);if(i<0)continue;const t=inv(v[i]);B.push([i,v.map(a=>mod(a*t))]);B.sort((a,b)=>a[0]-b[0]);}
  return {rank:B.length,reduce};
 }
 const ass=[];
 let spikes=0;
 for(let i=0;i<d;i++){
  const m=new Map();
  for(const w of plan){
   const S=span(w.cols.slice(i+1)),u=S.reduce(w.curr),v=S.reduce(w.cols[i]),j=v.findIndex(a=>a);
   if(j<0)continue;
   const t=mod(-u[j]*inv(v[j]));
   if(u.some((a,h)=>mod(a+t*v[h])))continue;
   const mass=P**BigInt(d-S.rank)*(w.isCentral?P-1n:1n);
   m.set(t,(m.get(t)??Z)+mass);spikes++;
  }
  let pick=0;
  if(m.size<p){while(m.has(pick))pick++;}
  else for(const [a,v] of m)if(v<m.get(pick))pick=a;
  ass.push(pick);
  for(const w of plan)w.curr=w.curr.map((a,h)=>mod(a+pick*w.cols[i][h]));
 }
 const live=[];
 for(let i=0;i<plan.length;i++){
  const w=plan[i];
  if(w.isCentral){assert(!zero(w.curr));live.push(w.curr);}
  else if(!w.curr[0])live.push(words[i].x.map(mod));
 }
 assert(live.length<p);
 const b=[];
 for(let i=0;i<d;i++){
  const forbid=new Set();
  for(const v of live)if(v[i]&&v.slice(i+1).every(x=>!x)){
   let c=0;for(let j=0;j<i;j++)c=mod(c+v[j]*b[j]);forbid.add(mod(-c*inv(v[i])));
  }
  let t=0;while(forbid.has(t))t++;b.push(t);
 }
 for(let i=0;i<plan.length;i++){const w=plan[i];assert(w.isCentral?dot(w.curr,b):w.curr[0]||dot(words[i].x,b));}
 return {a:ass,b,spikes,k1,k2,constraints:live.length};
}
function normal(W,d){
 const x=list(d,()=>0),z=list(d*(d-1)/2,()=>0);
 for(const [j,s] of W){for(let i=j+1;i<d;i++)z[i*(i-1)/2+j]+=s*x[i];x[j]+=s;}
 return {x,z};
}
function direct(W,a,b,p){
 let x=0,y=0,z=0;
 for(const [i,s] of W){const xx=s*a[i],yy=s*b[i],zz=s<0?a[i]*b[i]:0;z=(z+zz+x*yy)%p;x=(x+xx)%p;y=(y+yy)%p;}
 return Boolean((x%p+ p)%p||(y%p+p)%p||(z%p+p)%p);
}
let rng=0x2336040;
const rnd=n=>(rng=(Math.imul(rng,1664525)+1013904223)>>>0)%n;
const totals={cases:0,words:0,spikeEvents:0,remainingConstraints:0};
for(let trial=0;trial<160;trial++){
 const d=2+trial%6,p=67, W=[];
 for(let k=0;k<12;k++){
  let j=rnd(d),i=rnd(d-1);if(i>=j)i++;
  W.push([[i,1],[j,1],[i,-1],[j,-1]]);
 }
 for(let k=0;k<29;k++){const Q=list(6+i32(k),()=>[rnd(d),rnd(5)<2?-1:1]);const n=normal(Q,d);if(n.x.some(v=>v))W.push(Q);}
 const U=W.map(w=>normal(w,d)),g=discriminate(d,p,U);
 assert(W.every(w=>direct(w,g.a,g.b,p)));
 totals.cases++;totals.words+=W.length;totals.spikeEvents+=g.spikes;totals.remainingConstraints+=g.constraints;
}
function i32(k){return k%7;}
for(const [p,d] of [[5,4],[13,2],[17,3]]){
 const W=list(p,i=>[...list(i,()=>[0,1]),[1,1]]);W.push([[0,1]]);
 W.push([[0,1],[1,1],[0,-1],[1,-1]]);
 const g=discriminate(d,p,W.map(w=>normal(w,d)));
 assert(W.every(w=>direct(w,g.a,g.b,p)));
 assert(g.constraints>=2); // some noncentral word vanishes on a, then b rescues it
 totals.cases++;totals.words+=W.length;totals.spikeEvents+=g.spikes;totals.remainingConstraints+=g.constraints;
}
totals.exactProbabilityControls=0;
for(const [p,d] of [[3,3],[5,2]]){
 const all=(n)=>n?list(p,i=>all(n-1).map(w=>[i,...w])).flat():[[]];
 const V=all(d), ab=[[0,1],[1,1]],central=[[0,1],[1,1],[0,-1],[1,-1]];
 let A=0,C=0;
 for(const a of V)for(const b of V){const e=(a[0]+a[1])%p===0&&(b[0]+b[1])%p===0;assert(direct(ab,a,b,p)||e);A+=e;C+=!direct(central,a,b,p);}
 assert.equal(A,p**(2*d-2));
 assert.equal(C,p**(2*d-1)+p**(2*d-2)-p**(2*d-3));
 totals.exactProbabilityControls+=2*V.length**2;
}
console.log(JSON.stringify(totals));
