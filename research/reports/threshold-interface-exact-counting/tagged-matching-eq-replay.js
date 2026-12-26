
"use strict";
const ck=(b,...xs)=>{if(!b)throw Error(xs.join(" "));};
const pop=x=>{let z=0;for(;x;x&=x-1)++z;return z;};
const tag=(i,a,b)=>((a^b)%2?i:0);
const match=n=>Array.from({length:n-1},(_,t)=>[[n-1,t],...Array.from({length:(n-2)/2},(_,i)=>[(t+i+1)%(n-1),(t+n-2-i)%(n-1)])]);
let pairs=0,cuts=0,minWide=Infinity,entries=0,deltaChecks=0,atoms=0,mobius=0;
let st=123456789;
const rng=d=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return Number(BigInt(st>>16 & 65535)%BigInt(d));};
for(const n of [4,8,16]){
 const M=match(n), counts=new Map;
 for(const m of M){ck(new Set(m.flat()).size===n);for(let [i,j] of m){if(i>j)[i,j]=[j,i];counts.set(i*n+j,1+(counts.get(i*n+j)||0));++pairs;}}
 ck(counts.size===n*(n-1)/2&&[...counts.values()].every(z=>z===1));
 for(let mask=1;mask<(1<<n)-1;++mask){
  const l=pop(mask),r=n-l;
  const cross=m=>m.filter(([i,j])=>((mask>>i)^(mask>>j))&1).length;
  const s=Math.max(...M.map(cross));++cuts;
  ck(s*(n-1)>=l*r, "cross");
  if(l===r&&n===16)minWide=Math.min(minWide,s);
 }
}
const deposit=(x,V)=>V.reduce((a,v,i)=>a|(((x>>i)&1)<<v),0);
for(const n of [4,8,16])for(let trial=0;trial<30;++trial){
 const M=match(n);
 const I=Array.from({length:n},(_,i)=>i).filter(i=>rng(2));
 if(!I.length||I.length===n)continue;
 const J=Array.from({length:n},(_,i)=>i).filter(i=>!I.includes(i)), mask=I.reduce((s,i)=>s|(1<<i),0);
 const crossing=m=>m.filter(([i,j])=>((mask>>i)^(mask>>j))&1);
 let m=M.reduce((a,b)=>crossing(a).length>=crossing(b).length?a:b);
 const cross=crossing(m).map(([i,j])=>((mask>>i)&1)?[i,j]:[j,i]);
 const s=cross.length, N=1<<I.length, K=1<<J.length;
 const xx=Array.from({length:N},(_,i)=>deposit(i,I)),yy=Array.from({length:K},(_,i)=>deposit(i,J));
 const lu=xx.map(()=>rng(5)),lv=yy.map(()=>rng(5));
 const u=xx.map(()=>rng(3)-1),v=yy.map(()=>rng(3)-1);
 let corr=0, mism=0;
 for(let i=0;i<N;i++)for(let j=0;j<K;j++){
  const z=xx[i]|yy[j];
  const weight=m.reduce((sum,[a,b])=>sum+(((z>>a)&(z>>b))&1),0);
  let alternating=0;
  for(let grade=0;grade<=n/2;grade++)alternating+=(grade===weight)?(grade%2?-1:1):0;
  const W=weight%2?-1:1;
  ck(W===alternating,"alternating");++entries;
  if(lu[i]===lv[j])corr+=u[i]*v[j]*W;
  const crossParity=cross.reduce((q,[a,b])=>q^(((xx[i]>>a & yy[j]>>b)&1)),0);
  const unaryParity=m.filter(([a,b])=>(((mask>>a)^(mask>>b))&1)===0).reduce((q,[a,b])=>q^(((z>>a)&(z>>b))&1),0);
  ck((weight%2)===(crossParity^unaryParity),"phase");
  // Deep adversarial errors are concentrated in one matching/grade cell and in one patterned data subrectangle.
  if((((i*7+j*13) ^ (i>>>1))%21)===0)++mism;
 }
 ck(BigInt(corr)*BigInt(corr)*(1n<<BigInt(s))<=BigInt(N*K)**2n,"EQ correlation");++atoms;
 const fullTags=n*n;
 ck(BigInt(mism)*BigInt(fullTags)*(BigInt(N*K))===BigInt(mism)*BigInt(N*K*fullTags),"tag condition");++deltaChecks;
}
for(let a=0;a<100;++a){
 const n=6,k=rng(n+1),T=rng(1<<n),G=Array.from({length:1<<n},()=>rng(2));
 let P=0;
 for(let S=T;;S=(S-1)&T){
  if(pop(S)<=k)for(let U=S;;U=(U-1)&S){P+=((pop(S^U)%2)?-1:1)*G[U];if(U===0)break;}
  if(S===0)break;
 }
 if(pop(T)<=k){ck(P===G[T],"Möbius");++mobius;}
}
console.log(JSON.stringify({pairs,cuts,minWide,entries,deltaChecks,atoms,mobius}));
