'use strict';
const A=require('node:assert/strict');
let seed=20261129;
const rnd=m=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%m);
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n};
const subset=(x,y)=>(x&y)===x;
function closure(H){
 const out=[...new Set(H)], seen=new Set(out);
 for(let i=0;i<out.length;i++)for(let j=0;j<=i;j++){
  const x=out[i]&out[j];if(!seen.has(x)){seen.add(x);out.push(x);}
 }
 return out.sort((x,y)=>pop(x)-pop(y));
}
let kept=0,matches=0,maxImages=0,distinctW=0,withE0=0,positiveM=0;
for(let test=0;test<5000;test++){
 const a0=2+rnd(5), priv=1+rnd(3), N=3+a0+priv,U=(1<<N)-1,P=7;
 const marks=Array.from({length:a0},(_,i)=>1<<(i+3));
 const seedsets=[0,1,2,4,3,5,6,P,...marks.map(x=>P|x)];
 let usedPair=new Set();
 for(let i=0;i<a0;i++)for(let j=i+1;j<a0;j++) if(rnd(5)<2){
   seedsets.push(P|marks[i]|marks[j]);usedPair.add(i+':'+j);
 }
 for(let k=0;k<priv;k++){
   let bits=0; const i=rnd(a0);
   if(rnd(3))bits=marks[i];
   const z=1<<(3+a0+k);seedsets.push(P|bits|z);seedsets.push(z);
 }
 for(let k=0;k<4;k++){
  let r=rnd(1<<N);if(subset(P,r))r^=(1<<rnd(3));
  if(r&~P)seedsets.push(r);
 }
 for(const mark of marks)seedsets.push(mark);
 const G=closure(seedsets), gset=new Set(G), rk=new Map();
 if(gset.has(U))continue;
 for(const x of G){let d=0;for(const y of rk.keys())if(x!==y&&subset(y,x))d=Math.max(d,rk.get(y)+1);rk.set(x,d);}
 if(rk.get(P)!==3||Math.max(...rk.values())>5)continue;
 const up=G.filter(S=>subset(P,S)), Rs=G.filter(S=>!subset(S,P)&&!subset(P,S));
 const F=up.filter(S=>rk.get(S)===4), B=F.map(S=>S&~P);
 A(B.every((x,i)=>B.every((y,j)=>i===j||!(x&y))));
 const E0=U&~(P|B.reduce((a,b)=>a|b,0));
 const Q0=up.filter(S=>rk.get(S)===5&&(S&E0)), Q1=up.filter(S=>rk.get(S)===5&&!(S&E0));
 if(Q0.length)withE0++;
 for(let y=E0;y;y&=y-1)A(up.filter(x=>x&(y&-y)).length<=1);
 const K=S=>B.reduce((out,b,i)=>out|((b&S)?1<<i:0),0);
 const m=S=>Q1.filter(Q=>pop(K(Q)&K(S))>=2).length;
 for(const Q of Q1)A(pop(K(Q))>=2);
 for(let i=0;i<Q1.length;i++)for(let j=0;j<i;j++)A(pop(K(Q1[i])&K(Q1[j]))<=1);
 const W=B.map((b,i)=>{let S=Rs.find(x=>x&b);return S===undefined?null:S&F[i]});
 const V=Q0.map(Q=>{let S=Rs.find(x=>x&Q&E0);return S===undefined?null:S&Q});
 const witnesses=[...W,...V].filter(x=>x!==null);
 A.equal(new Set(witnesses).size,witnesses.length);
 distinctW+=witnesses.length;
 let M=0, sum=0;
 for(const S of Rs){
  const img=Q1.filter(Q=>pop(K(Q)&K(S))>=2).map(Q=>S&Q);
  A.equal(new Set(img).size,img.length);
  A(img.every(x=>Rs.includes(x)&&!witnesses.includes(x)&&m(x)===1));
  A.equal(img.length,m(S));M=Math.max(M,img.length);sum+=img.length;matches+=img.length;
 }
 if(M)positiveM++;
 maxImages=Math.max(maxImages,M);
 A(sum<=M*(Rs.length+1-M));
 kept++;
}
A(kept>1000&&positiveM>100&&distinctW>1000&&withE0>300);
console.log({kept,positiveM,withE0,distinctW,matches,maxImages});
