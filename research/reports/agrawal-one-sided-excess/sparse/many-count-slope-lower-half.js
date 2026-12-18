"use strict";
// Exact acceptance uses only BigInt fixed-point intervals.
// Floating point is used solely to pick one of three valid bisections.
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
  if(x[0]<0||x[1]>=64n*F)throw Error("exp domain");
  let s=ONE,t=ONE;
  const N=x[1]<12n*F?64:128;
  for(let j=1;j<=N;j++){t=div(mul(t,x),nat(BigInt(j)));s=add(s,t);}
  const next=div(mul(t,x),nat(BigInt(N+1)));
  const tail=div(next,sub(ONE,div(x,nat(BigInt(N+2)))));
  return div(ONE,[s[0],s[1]+tail[1]]);
}

const EINV=expm(ONE), LOG2=log(TWO);
function logPositive(x) {
  let y=[x[0]<F?F:x[0],x[1]<F?F:x[1]], s=ZERO;
  while(y[0]>=2n*F){y=div(y,TWO);s=add(s,LOG2);}
  return add(s,log(y));
}
const fmax=x=> {
  if(x[0]<=F&&F<=x[1]) return EINV[1];
  const t=x[1]<F?x[1]:x[0];
  return mul([t,t],expm([t,t]))[1];
};
const max0=x=>x<0n?0n:x;
let fact=1n;
const coeff=new Array(32);
for(let k=1n;k<32n;k++){fact*=k;coeff[Number(k)]=rat(k**k,fact);}
const devCache=new Map(), massCache=new Map();
function devs(u,l,m){
 const key=u.toString()+":"+l.toString()+":"+m;
 if(devCache.has(key))return devCache.get(key);
 const U=rat(u,P), V=rat(l,P), D=[mul(V,L(mul(U,V)))];
 for(let k=1;k<=m;k++){
   const K=nat(BigInt(k)), d=sub(V,K), oneKU=sub(ONE,mul(K,U));
   const dd=d.map(max0);
   const pos=mul(dd,L(div(mul(U,dd),oneKU)));
   const lk=mul(K,logPositive(div(V,K)));
   D.push(sub(pos,lk).map(max0));
 }
 devCache.set(key,D);
 return D;
}
function masses(u,m){
 const key=u.toString()+":"+m;
 if(massCache.has(key))return massCache.get(key);
 const U=rat(u,P), M=[ONE];let prod=ONE;
 for(let k=1;k<=m;k++){
   prod=mul(prod,sub(ONE,mul(nat(BigInt(k-1)),U)));
   const K=nat(BigInt(k)), KU=mul(K,U);
   M.push(mul(mul(coeff[k],prod),expm(mul(mul(K,sub(ONE,KU)),L(KU)))));
 }
 massCache.set(key,M);return M;
}
function exact(v,m){
 const [u0,u1,l0,l1,a0,a1]=v;
 const dl=devs(u0,l0,m),dh=devs(u1,l1,m),ma=masses(u1,m);
 const a=[rat(a0,P)[0],rat(a1,P)[1]]; let sf=ZERO;
 for(let k=0;k<=m;k++){
   const f=fmax(mul(a,[dl[k][0],dh[k][1]]));
   sf=add(sf,mul(ma[k],[f,f]));
 }
 return mul(sqrt(a),sf)[1];
}
let total=0, globalSlack=F, splitsTotal=0;
let records=[];

for(let m=2;m<32;m++){
 const M=BigInt(m);
 const nMain=2n*(M+1n), nOdd=2n*M+1n;
 const pieces=[
   ["main",[0n,ceil(P,nMain),M*P,(M+1n)*P,0n,P]],
   ["odd",[P/nOdd,ceil(P,nOdd),M*P,(2n*M+1n)*P/2n,0n,P]]
 ];
 for(const [type,domain] of pieces){
  let stack=[domain],leaves=0,splits=0,slack=F;
  while(stack.length){
   const box=stack.pop(),bound=exact(box,m);
   if(bound<EINV[0]){leaves++;const s=EINV[0]-bound;if(s<slack)slack=s;continue;}
   let children=null,best=null;
   for(let j=0;j<6;j+=2){
    const mid=(box[j]+box[j+1])/2n;
    if(mid===box[j]||mid===box[j+1])continue;
    const l=box.slice(),r=box.slice();l[j+1]=mid;r[j]=mid;
    const score=exact(l,m)+exact(r,m);
    if(best===null||score<best){best=score;children=[l,r];}
   }
   if(!children||splits++>=15000)throw Error("cover did not close: "+type+" "+m);
   stack.push(...children);
  }
  if(leaves!==splits+1||slack<=0n)throw Error("invalid cover");
  total+=leaves;splitsTotal+=splits;if(slack<globalSlack)globalSlack=slack;
  records.push([m,type,leaves,slack.toString()]);
  devCache.clear();massCache.clear();
 }
}
console.log(JSON.stringify({lo:2,hi:32,pMin:"1/2",total,splitsTotal,scale:F.toString(),minSlack:globalSlack.toString(),records}));
