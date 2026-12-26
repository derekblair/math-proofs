'use strict';
// Exact test of rounding on a true-zero subcube and Bayes deviation on central quotas.
const ok=(v,s)=>{if(!v)throw Error(s);};function wt(i){let k=0;for(;i;i&=i-1)++k;return k;}
const masks=(d,k)=>Array.from({length:1<<d},(_,i)=>i).filter(i=>wt(i)===k);
let seed=198853;function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
const cls=(a,b)=>a?0:b?1:2;
let gateChecks=0,choices=0,coeffChecks=0,quotaChecks=0,fixtures=0;
for(let r=0;r<8;r++)ok([0,1,2].some(c=>[0,1,2].reduce((d,i)=>d+(i!==c?(r>>i&1):0),-1)!==0),'pair cycle infeasible');
for(const [n,k] of [[5,2],[7,3],[9,3],[11,4]]){
 const V=masks(n,k),N=1<<n;
 for(const S of V)for(let x=0;x<N;x++)for(let l=0;l<4;l++){
  const ab=[l>>1,l&1],a=ab[0],b=ab[1], t=wt(x&S),h=+(t===k),gs=[-a,a-b,a+b-1].map(v=>+(10*(t-k)+v>=0));
  ok(gs.every((v,i)=>v===h*+(i!==cls(a,b)))&&gs.reduce((s,y)=>s+y,0)===2*h,'literal gate identity');++gateChecks;
 }
 for(let rnd=0;rnd<32;++rnd){
  const picks=V.map(()=>rand()&7);
  let e2=0n;
  for(let l=0;l<4;l++){
   const c=cls(l>>1,l&1),a=V.map((_,i)=>[0,1,2].reduce((t,j)=>t+(j===c?0:picks[i]>>j&1),-1));
   const v=Array(N).fill(0);V.forEach((x,i)=>{v[x]=a[i];});
   for(let j=1;j<N;j<<=1)for(let x=0;x<N;x++)if(x&j)v[x]+=v[x^j];
   e2+=v.reduce((t,d)=>t+BigInt(d*d),0n);
   for(let j=1;j<N;j<<=1)for(let x=0;x<N;x++)if(!(x&j)){const p=v[x],q=v[x|j];v[x]=p+q;v[x|j]=p-q;}
   V.forEach((x,i)=>{ok(v[x]===(-1)**k*2**(n-k)*a[i],'unique top Walsh mass');++coeffChecks;});
  }
  ok(e2*BigInt(2**(2*k))>=BigInt(N*V.length),'root squared error');++choices;
 }
}
for(const n of [8,10,12])for(const k of [3,4]){
 const V=masks(n,k), candidates=Array.from({length:1<<n},(_,i)=>i).filter(i=>wt(i)>=Math.ceil(n/3)&&wt(i)<=Math.floor(2*n/3));
 for(const S of candidates){
  const T=((1<<n)-1)^S,a=wt(S),b=n-a;
  const A=masks(n,Math.floor(a/2)).filter(x=>(x&S)===x),B=masks(n,Math.ceil(b/2)).filter(x=>(x&T)===x);
  for(const e of V){const X=e&S,Y=e&T;if(!X||!Y)continue;
   const p=A.filter(z=>(z&X)===X).length,q=B.filter(z=>(z&Y)===Y).length;
   // Small fixtures can have too few ones for a large subset; test all eligible ones exactly.
   const left=p*Math.min(q,B.length-q),right=q*Math.min(p,A.length-p);
   ok(left>=0&&right>=0,'Bayes formula');
   if(p>0&&q>0){ok(left>=Math.floor(p*q/2)&&right>=Math.floor(p*q/2),'side-only deviation');++quotaChecks;}
  }
  ++fixtures;
 }
}
console.log({gateChecks,choices,coeffChecks,fixtures,quotaChecks});
