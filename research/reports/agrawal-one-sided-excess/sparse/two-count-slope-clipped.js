"use strict";
// Exact acceptance uses only BigInt fixed-point intervals.
// Floating point is used solely to pick one of three valid bisections.
const mode=process.argv[2];
if(!["large","medium","n2"].includes(mode))throw Error("usage: node two-count-slope-clipped.js large|medium|n2");
const F=1n<<64n, P=120n*(1n<<24n), ZERO=[0n,0n], ONE=[F,F], TWO=[2n*F,2n*F];
const ceil=(a,b)=>(a+b-1n)/b;
const rat=(a,b)=>[a*F/b,ceil(a*F,b)];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]];
const sub=(x,y)=>[x[0]-y[1],x[1]-y[0]];
const mul=(x,y)=>{if(x[0]<0||y[0]<0)throw Error("negative multiplication");return [x[0]*y[0]/F,ceil(x[1]*y[1],F)];};
const div=(x,y)=>{if(x[0]<0||y[0]<=0)throw Error("invalid division");return [x[0]*F/y[1],ceil(x[1]*F,y[0])];};
const nat=(n)=>[n*F,n*F];
function isqrt(v) {
  if(v<0n) throw Error("negative sqrt");
  if(v<2n) return v;
  let x=1n<<BigInt(Math.ceil(v.toString(2).length/2));
  for(;;){const y=(x+v/x)/2n;if(y>=x)return x;x=y;}
}
const sqrt=x=>[isqrt(x[0]*F),isqrt(x[1]*F)+1n];
function L(x){
  if(x[0]<0||x[1]>=F)throw Error("L domain");
  let s=ZERO, p=ONE;
  for(let j=0;j<64;j++){s=add(s,div(p,nat(BigInt(j+1))));p=mul(p,x);}
  const tail=div(div(p,nat(65n)),sub(ONE,x));
  return [s[0],s[1]+tail[1]];
}
function log(x){
  if(x[0]<F)throw Error("log domain");
  const z=div(sub(x,ONE),add(x,ONE)), z2=mul(z,z);
  let s=ZERO,p=z;
  for(let j=0;j<20;j++){s=add(s,div(p,nat(BigInt(2*j+1))));p=mul(p,z2);}
  const tail=div(div(p,nat(41n)),sub(ONE,z2));
  return mul(TWO,[s[0],s[1]+tail[1]]);
}
function expm(x){
  if(x[0]<0||x[1]>=12n*F)throw Error("exp domain");
  let s=ONE,t=ONE;
  for(let j=1;j<=64;j++){t=div(mul(t,x),nat(BigInt(j)));s=add(s,t);}
  const next=div(mul(t,x),nat(65n));
  const tail=div(next,sub(ONE,div(x,nat(66n))));
  return div(ONE,[s[0],s[1]+tail[1]]);
}
const EINV=expm(ONE);
const fmax=x=> {
  if(x[0]<=F&&F<=x[1]) return EINV[1];
  const t=x[1]<F?x[1]:x[0];
  return mul([t,t],expm([t,t]))[1];
};
const max0=x=>x<0n?0n:x;
const memo=new Map(), LOG2=log(TWO);
function logPositive(x) {
  let y=[x[0]<F?F:x[0],x[1]<F?F:x[1]], s=ZERO;
  while(y[0]>=2n*F){y=div(y,TWO);s=add(s,LOG2);}
  return add(s,log(y));
}
function endpoints(u,l){
  const key=u.toString()+":"+l.toString();
  if(memo.has(key))return memo.get(key);
  const V=rat(l,P);
  if(mode==="n2"){
    if(u!==P/2n)throw Error("n=2 only");
    const r=sub(ONE,div(V,TWO));
    const d0=mul(TWO,logPositive(div(ONE,r)));
    const d1=logPositive(div(ONE,mul(V,sub(TWO,V))));
    const rec=[d0,d1,rat(1n,2n)];memo.set(key,rec);return rec;
  }
  const U=rat(u,P), d=sub(V,ONE), oneU=sub(ONE,U);
  const d0=mul(V,L(mul(U,V)));
  const d1=sub(mul(d,L(div(mul(U,d),oneU))),log(V)).map(max0);
  const m1=expm(mul(oneU,L(U)));
  const z=[d0,d1,m1];memo.set(key,z);return z;
}
function exact(v){
  const [u0,u1,l0,l1,a0,a1]=v;
  const [d0l,d1l]=endpoints(u0,l0), [d0h,d1h,m1]=endpoints(u1,l1);
  const ar=[rat(a0,P)[0],rat(a1,P)[1]];
  const f0=fmax(mul(ar,[d0l[0],d0h[1]])),f1=fmax(mul(ar,[d1l[0],d1h[1]]));
  return mul(sqrt(ar),add([f0,f0],mul(m1,[f1,f1])))[1];
}
const approxL=t=>t===0?1:-Math.log1p(-t)/t;
const approxF=t=>t*Math.exp(-t);
const mf=(a,b)=>a<=1&&1<=b?1/Math.E:Math.max(approxF(a),approxF(b));
function approx(box) {
 const [u0,u1,l0,l1,a0,a1]=box.map(x=>Number(x)/Number(P));
 const d0=(u,l)=>l*approxL(u*l);
 const d1=(u,l)=>(l-1)*approxL(u*(l-1)/(1-u))-Math.log(l);
 return Math.sqrt(a1)*(mf(a0*d0(u0,l0),a1*d0(u1,l1))+
   Math.exp(-(1-u1)*approxL(u1))*mf(a0*d1(u0,l0),a1*d1(u1,l1)));
}
if(mode==="n2"){
  const extreme=add([fmax(rat(40n,9n)),fmax(rat(40n,9n))],
    mul(rat(1n,2n),[fmax(rat(16n,9n)),fmax(rat(16n,9n))]))[1];
  if(extreme>=EINV[0])throw Error("n=2 tiny-probability endpoint did not close");
}
const domains={
  large:[0n,P/10n,11n*P/8n,2n*P,0n,P],
  medium:[P/10n,P/3n,P,2n*P,0n,P],
  n2:[P/2n,P/2n,P,255n*P/128n,0n,P]
};
let stack=[domains[mode]], leaves=0, bisections=0, slack=F;
while(stack.length){
 const box=stack.pop(), bound=exact(box);
 if(bound<EINV[0]){leaves++;const s=EINV[0]-bound;if(s<slack)slack=s;continue;}
 let children=null, score=Infinity;
 for(let j=0;j<6;j+=2){
   const m=(box[j]+box[j+1])/2n;
   if(m===box[j]||m===box[j+1])continue;
   const l=box.slice(),r=box.slice();l[j+1]=m;r[j]=m;
   const z=approx(l)+approx(r);if(z<score){children=[l,r];score=z;}
 }
 if(!children||bisections++>=100000)throw Error("cover did not close");
 stack.push(...children);
}
if(leaves!==bisections+1||slack<=0n)throw Error("invalid cover");
console.log(JSON.stringify({mode,leaves,bisections,scale:F.toString(),minimumSlack:slack.toString()}));
