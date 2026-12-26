"use strict";
const chk=c=>{if(!c)throw Error('bad check')};
const gcd=(a,b)=>b?gcd(b,a%b):a;
let cExact=0,cDual=0,cRound=0,cBlocks=0;
for(const Q of [4,8,16,32]){
 const h=Q/2;
 // Numerator in Z[w]/(w^(Q/2)+1), common denominator Q^2.
 for(let t=0;t<=Q;t++)for(let s=0;s<Q;s++){
  const f=Array(h).fill(0);f[0]+=t*Q;
  const add=(p,c)=>{p=(p%Q+Q)%Q;f[p%h]+=p<h?c:-c};
  for(let k=1;k<Q;k++){
   const d=gcd(Q,k),l=Q/d;
   for(let j=0;j<l;j++){
    add(k*(s-j),-d*j);add(k*(s-t-j),d*j);
   }
  }
  f[0]-=s<t?Q*Q:0;
  chk(f.every(x=>x===0));cExact++;
 }
}
for(let B=2;B<=12;B++){
 const Q=2**B,h=Q/2;
 // g(k)=(1-i*cot(pi*k/Q))/(2Q).
 const gi=k=>-1/(2*Q*Math.tan(Math.PI*k/Q));
 for(let k=0;k<Q;k++){
  let z=0;for(let s=1;s<h;s++)z+=Math.sin(2*Math.PI*((s*k)%Q)/Q)/s;
  chk(Math.abs(z)<=1+Math.PI+1e-11);cDual++;
 }
 for(let d=1;d<=h/2;d*=2){
  for(let ref of [false,true]){
   const ss=v=>ref?Q-v:v;
   for(let D of [0.25,0.125,0.0625]){
    const L=Math.max(1,D*d);let u=0;
    for(let a=d;a<2*d;a+=L)for(let t=0;t<L;t++)u+=Math.abs(gi(ss(a))-gi(ss(a+t)));
    chk(u<=Math.PI/8*D+1e-11);cBlocks++;
   }
  }
 }
}
for(let Q of [4,8,16,32,64,128,256]) for(let q of [4,8,16,32,64,128,256])
 for(let x=0;x<Q;x++){
  const y=Math.floor((2*q*x+Q)/(2*Q));
  chk(2*Math.abs(q*x-Q*y)<=Q);cRound++;
 }
console.log(JSON.stringify({cyclotomicStep:cExact,hilbertNumeric:cDual,blocksNumeric:cBlocks,phaseRounding:cRound}));
let pairwise=0;
const P=8;
const mul=(a,b)=>{
 let c=0;
 while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&8)a^=11}
 return c;
};
for(let t=0;t<20;t++){
 const numer=Array.from({length:P},(_,j)=>(t*t+13*j+7*j*j+t*j)%9);
 for(let mask=0;mask<256;mask++){
  let ex=0,ex2=0,vs=0;
  for(let j=0;j<P;j++)if(mask>>j&1)vs+=numer[j]*(P-numer[j]);
  for(let a=0;a<P;a++)for(let b=0;b<P;b++){
   let z=0;
   for(let j=0;j<P;j++)if(mask>>j&1)z+=P*Number((mul(a,j)^b)<numer[j])-numer[j];
   ex+=z;ex2+=z*z;
  }
  chk(ex===0&&ex2===P*P*vs);pairwise++;
 }
}
console.log(JSON.stringify({pairwiseExactCenteredVariance:pairwise}));
