"use strict";
// Exact nearest-third optimizing-center proof for the binary fixed-three-survivor channel.
const F=2n**48n;
function fl(x,y){if(y<=0n)throw Error("den");const q=x/y;return x<0n && x%y!==0n?q-1n:q}
function ce(x,y){return -fl(-x,y)}
const rat=(a,b=1)=>{a=BigInt(a);b=BigInt(b);return [fl(a*F,b),ce(a*F,b)]};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const neg=a=>[-a[1],-a[0]];
const sub=(a,b)=>add(a,neg(b));
const mn=a=>a.reduce((s,t)=>s<t?s:t);
const mx=a=>a.reduce((s,t)=>s>t?s:t);
const mul=(a,b)=>{const t=a.flatMap(x=>b.map(y=>x*y));return [fl(mn(t),F),ce(mx(t),F)]};
const sq=a=>{if(a[0]<=0n&&a[1]>=0n)return [0n,ce(mx(a.map(x=>x*x)),F)];const t=a.map(x=>x*x);return [fl(mn(t),F),ce(mx(t),F)]};
const div=(a,b)=>{if(b[0]<=0n)throw Error("denominator inconclusive");
  const p=a.flatMap(x=>b.map(y=>fl(x*F,y))),q=a.flatMap(x=>b.map(y=>ce(x*F,y)));
  return [mn(p),mx(q)];};
const z=rat(0),one=rat(1),two=rat(2),three=rat(3);
const sum=ar=>ar.reduce((a,b)=>add(a,b),z);
function ln_at(x,d) {
 const t=fl((x-d)*F,x+d),r=fl(t*t,F);
 let pow=t,a=0n;
 for(let i=0n;i<16n;i++){a+=fl(pow,2n*i+1n);pow=fl(pow*r,F);}
 return [2n*a,2n*a+200n];
}
const ln2=ln_at(2n,1n);
function logpoint(v){
 if(v<=0n)throw Error("cannot enclose log");
 let x=v,d=F,k=0n;
 while(x<d){x*=2n;k--;}
 while(x>=2n*d){d*=2n;k++;}
 const a=ln_at(x,d);
 return k>=0n?[a[0]+k*ln2[0],a[1]+k*ln2[1]]:[a[0]+k*ln2[1],a[1]+k*ln2[0]];
}
const ln=a=>[logpoint(a[0])[0],logpoint(a[1])[1]];
const jet=(a,b=z,c=z)=>[a,b,c];
const jsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const jneg=a=>a.map(neg);
function jmul(a,b){return [
 mul(a[0],b[0]), add(mul(a[1],b[0]),mul(a[0],b[1])),
 sum([mul(a[2],b[0]),mul(two,mul(a[1],b[1])),mul(a[0],b[2])])
];}
const jprod=(...x)=>x.reduce(jmul);

const jj=(a,b=0,c=0)=>jet(rat(a),rat(b),rat(c));
const ja=(a,b)=>a.map((x,i)=>add(x,b[i]));
const jscale=(a,r)=>jmul(a,jet(r));
function jinv(b){
 const u=div(one,b[0]), u2=sq(u), k=mul(b[1],u2);
 return [u,neg(k),sub(mul(two,mul(u,mul(b[1],k))),mul(b[2],u2))];
}
const jd=(a,b)=>jmul(a,jinv(b));
const jl=a=>[ln(a[0]),div(a[1],a[0]),sub(div(a[2],a[0]),sq(div(a[1],a[0])))];
const js=ar=>ar.reduce(ja,jj(0));
const je=a=>jneg(jmul(a,jl(a)));
function row(t,q,z){
 const l=jsub(jj(1),q),a=ja(jscale(l,rat(1,2)),z),b=jsub(jscale(l,rat(1,2)),z);
 const D=jprod(jsub(jj(1),t),jsub(jj(1),jscale(t,rat(2))));
 const pure=x=>jprod(x,jsub(x,t),jsub(x,jscale(t,rat(2))));
 const S=jd(jprod(jj(3),q,l),jsub(jj(1),t));
 const C0=pure(l),C3=pure(q),M=jprod(jj(6),a,q,b);
 const p=[C0,jprod(jj(3),q,a,jsub(a,t)),M,jprod(jj(3),a,q,jsub(q,t)),
             jprod(jj(3),q,b,jsub(b,t)),jprod(jj(3),b,q,jsub(q,t)),C3].map(y=>jd(y,D));
 return [js(p.map(je)),S,p[2],p];
}
function R(t,sig){
 const q=jsub(jet(rat(1,2)),jscale(t,rat(sig,2))),l=jsub(jj(1),q);
 const D=jprod(jsub(jj(1),t),jsub(jj(1),jscale(t,rat(2))));
 const pure=x=>jprod(x,jsub(x,t),jsub(x,jscale(t,rat(2))));
 const p=[pure(l),jprod(jj(3),q,l,jsub(l,t)),jprod(jj(3),l,q,jsub(q,t)),pure(q)].map(y=>jd(y,D));
 return jd(js(p.map(je)),jd(jprod(jj(3),q,l),jsub(jj(1),t)));
}
function L(t,q,z,r){const [h,s,m]=row(t,q,z);return jd(jsub(h,jmul(r,s)),m);}
const dot=(t,sig,res,j)=>{
 const Q=res===2?1:0;
 const u=rat(3*j+3*Q-res,3);
 const par=(res-Q-j)&1;
 return L(t,ja(jet(rat(1,3)),jscale(t,u)),jscale(t,rat(par,2)),R(t,sig));
};

const tb=[0n,rat(1,36)[1]], qb=[rat(1,10)[0],rat(2,3)[1]];
function divide(a){let m=(a[0]+a[1])/2n;return [[a[0],m],[m,a[1]]];}
function convex(sig,p){
 let count=0,peak=0,min=null,todo=[[tb,qb,0]];
 while(todo.length){
  const [t,q,d]=todo.pop(); ++count;if(d>30||count>500000)throw Error("uncovered convexity "+[sig,p,t+":"+q]);
  const v=L(jet(t),jet(q,one),jet(mul(rat(p,2),t)),R(jet(t),sig))[2][0];
  if(v>0n){peak=Math.max(peak,d);if(min===null||v<min)min=v;continue;}
  if(d%4===0)for(const u of divide(t))todo.push([u,q,d+1]);
  else for(const u of divide(q))todo.push([t,u,d+1]);
 }
 return [count,peak,min.toString()];
}
function compare(sig,res,j,k){
 let count=0,peak=0,min=null,todo=[[tb,0]];
 while(todo.length){
  const [t,d]=todo.pop(); ++count;if(d>27||count>500000)throw Error("uncovered comparison "+[sig,res,j,k, t]);
  const T=jet(t,one);
  const v=jsub(dot(T,sig,res,j),dot(T,sig,res,k))[2][0];
  if(v>0n){peak=Math.max(peak,d);if(min===null||v<min)min=v;continue;}
  for(const u of divide(t))todo.push([u,d+1]);
 }
 return [count,peak,min.toString()];
}

function literalControl(){
 let cols=0;
 for(let n=36;n<=45;n++)for(let k=-3;k<=3;k++){
  const j=Math.floor((n+1)/3)+k,l=n-j,a=Math.ceil(l/2),b=l-a;
  const w=[...Array(a).fill(0),...Array(j).fill(1),...Array(b).fill(0)];
  const freq=Array(8).fill(0n);
  let total=0n;
  for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let z=y+1;z<n;z++) {
   freq[4*w[x]+2*w[y]+w[z]]++;
   total++;
  }
  if(freq[5]!==0n)throw Error("unlisted literal outcome");
  const probs=row(jet(rat(1,n)),jet(rat(j,n)),jet(rat(l&1,2*n)))[3];
  for(const [i,k] of [0,1,2,3,4,6,7].entries()){
   const [lo,hi]=probs[i][0];
   if(lo*total>F*freq[k]||hi*total<F*freq[k]) throw Error("strict interval missed literal row");
   cols++;
  }
 }
 if(cols!==490)throw Error("literal coverage");
 return cols;
}
const out={literalCoordinates:literalControl(),convex:[],comparisons:[]};
for(let sig of [0,1]) {
 for(let p of [0,1])out.convex.push({sig,p,receipt:convex(sig,p)});
 for(let r of [0,1,2])for(let j of [-3,-2,-1,1,2,3]){
  const k=Math.abs(j)===3?Math.sign(j):0;
  out.comparisons.push({sig,r,j,k,receipt:compare(sig,r,j,k)});
 }
}
if(out.convex.length!==4||out.comparisons.length!==36)throw Error("case coverage");
console.log(JSON.stringify(out));
