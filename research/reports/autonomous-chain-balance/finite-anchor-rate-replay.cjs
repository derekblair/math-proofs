'use strict';
const assert=require('node:assert/strict');
let checks=0, coarse=0,summaries=[];
let fac=[1n];for(let i=1;i<=300;i++)fac.push(fac.at(-1)*BigInt(i));
for(let n=3;n<=180;n++){
 const D=fac[n-1];
 let S1=0n,S2=0n,best=null,bestR=0;
 for(let r=1;r<=n-2;r++){
  const x=BigInt(r),N=BigInt(n), den1=N-x,den2=den1*(den1-1n);
  assert(D%den1===0n&&D%den2===0n);
  S1+=x*(D/den1);S2+=x*(x+1n)*(D/den2);
  const a=x*S2*D,b=S1*S1;
  const dd=4n*(3n*N+2n*x+1n),dn=x-1n;
  const num=4n*(x+2n)*(dd+dn)**2n,den=3n*(x+1n)*dd**2n;
  assert(a*den>=b*num);checks++;
  const cn=12n*N*(x+1n)+12n*N+(x-1n)*(x+1n),cd=9n*N*(x+1n);
  assert(a*cd>=b*cn);coarse++;
  if(best===null||a*best[1]<best[0]*b){best=[a,b];bestR=r;}
 }
 if([5,10,20,50,100,180].includes(n)){
  // convert ratios without overflow by scaling with integer division
  const v=Number(best[0]*10n**12n/best[1])/1e12;
  summaries.push({n,r:bestR,ratio:v,scaled:(v-4/3)*Math.sqrt(n)});
 }
}
function witness(m,k){
 let A=0n,B=0n,D=0n;
 for(let j=0;j<k;j++){const J=BigInt(j),M=BigInt(m);A+=(M-J+1n)*(M-J+2n);B+=(J+1n)*(M-J+1n);D+=(J+1n)*(J+2n);}
 const a=A*D,b=B*B;
 assert(3n*a>4n*b);
 const v=Number(a*10n**15n/b)/1e15;
 return {m,k,ratio:v,scaled:(v-4/3)*Math.sqrt(m+3)};
}
const limits=[100,10000,1000000,100000000].map(m=>witness(m,Math.floor(Math.sqrt(3*m))));
console.log(JSON.stringify({checks,coarse,summaries,limits}));
