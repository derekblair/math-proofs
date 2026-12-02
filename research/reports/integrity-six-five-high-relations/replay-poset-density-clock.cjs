'use strict';
const assert=require('node:assert/strict');
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{const g=gcd(a,b);return [a/g,b/g]};
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const neg=([a,b])=>[-a,b];
const sub=(a,b)=>plus(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const pow=(a,n)=>{let x=Q(1n);while(n--)x=mul(x,a);return x};
const val=([a,b])=>Number(a)/Number(b);
const int=(P,a,b)=>P.reduce((s,k,i)=>plus(s,mul(k,div(sub(pow(b,i+1),pow(a,i+1)),Q(BigInt(i+1))))),Q(0n));
const times=(A,B)=>{const out=Array.from({length:A.length+B.length-1},()=>Q(0n));A.forEach((a,i)=>B.forEach((b,j)=>out[i+j]=plus(out[i+j],mul(a,b))));return out};
const a=Q(1n,3n),t=Q(1n,2n),b=Q(2n,3n);
const p=[Q(1n,4n)],r=[Q(1n),Q(-2n),Q(1n)];
const ytail=[div(pow(b,4),Q(4n)),Q(0n),Q(0n),Q(0n),Q(-1n,4n)];
const z=mul(plus(int(p,a,t),int(r,t,b)),sub(ytail[0],div(pow(a,4),Q(4n))));
const lim=div(plus(int(times(p,ytail),a,t),int(times(r,ytail),t,b)),z);
const outcomes=[];
for(const L of [2,4,8,16,32,64,128,256]){
 const N=6*L-1;const clock=[2*L,3*L,4*L];
 // X,Y,X1,X2,Y1,Y2,Y3. 'atLeast' is a chain predecessor;
 // 'before' is the rank of its chain successor, or N+1 if none.
 const before=[clock[2],clock[2],N+1,N+1,clock[2],clock[2],clock[2]];
 const atLeast=[clock[0],clock[0],clock[1],clock[1],0,0,0];
 const req=[0,112,1,1,0,0,0];
 const dp=Array.from({length:N+1},()=>Array.from({length:128},()=>[0n,0n]));dp[0][0][0]=1n;
 for(let j=0;j<=N;j++)for(let mask=0;mask<128;mask++){
   const row=dp[j][mask];if(row[0]+row[1]===0n)continue;
   for(let c=0;c<7;c++)if(!(mask&(1<<c))&&(mask&req[c])===req[c]&&j>=atLeast[c]&&j<before[c]){
     const dest=dp[j][mask|(1<<c)];
     if(c===1&&(mask&1))dest[1]+=row[0]+row[1];
     else{dest[0]+=row[0];dest[1]+=row[1]}
   }
   if(j<N&&before.every((z,c)=>z!==j+1||(mask&(1<<c)))){
     const d=dp[j+1][mask];d[0]+=row[0];d[1]+=row[1];
   }
 }
 const [neg,pos]=dp[N][127],prob=Q(pos,pos+neg);
 outcomes.push([N,prob.map(x=>x.toString()),Math.abs(val(prob)-val(lim))]);
}
assert(outcomes[7][2]<0.001&&outcomes[7][2]<outcomes[0][2]);
console.log({limit:lim.map(x=>x.toString()),outcomes});
