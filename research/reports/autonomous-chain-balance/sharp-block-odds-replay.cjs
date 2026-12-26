'use strict';
const assert=require("node:assert/strict");
const fac=[1n];for(let k=1;k<=36;k++)fac.push(fac[k-1]*BigInt(k));
const pop=x=>{let r=0;while(x){r++;x&=x-1}return r};
function frac(c,d,u,v){return [
 fac[c+u+v]*fac[c]*fac[d+u+v]*fac[d],
 fac[c+u]*fac[c+v]*fac[d+u]*fac[d+v]];}
function bound(n,u,v){let c=Math.floor((n-u-v)/2);return frac(c,n-u-v-c,u,v);}
function solve(pred,anchor){
 const n=pred.length, all=(1<<n)-1, bit=1<<anchor,Q=all^bit;
 const suc=pred.reduce((s,m,i)=>s+(m&bit?1<<i:0),0);
 const memo=new Map([[0,1n]]);
 function E(S){if(memo.has(S))return memo.get(S);let val=0n;
   for(let t=S;t;t&=t-1){let b=t&-t,i=31-Math.clz32(b);if(!(pred[i]&S))val+=E(S^b)}
   memo.set(S,val);return val;
 }
 const I=[];let tot=0n;
 for(let S=Q;;S=(S-1)&Q){
  if((S&pred[anchor])===pred[anchor]&&!(S&suc)){
   let ideal=true;for(let t=S;t;t&=t-1){const b=t&-t,i=31-Math.clz32(b);if(pred[i]&~S){ideal=false;break;}}
   if(ideal){const w=E(S)*E(Q^S);I.push([S,w]);tot+=w;}
  }if(!S)break;
 }
 assert.equal(tot,E(all));
 return {I,weight:new Map(I),Q,tot};
}
function numbers(I,U,V){
 const out=[0n,0n,0n,0n];for(const [m,w] of I){
  const a=m&U,b=m&V;if((a&&a!==U)||(b&&b!==V))continue;
  out[(a?2:0)+(b?1:0)]+=w;
 }return out;
}
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
let seed=0x92a683fa;
function rng(n){seed=Math.imul(seed,1664525)+1013904223>>>0;return seed%n;}
const stats={fixtures:0,idealPairs:0,msize:0,groupTables:0,crossPositive:0,literal:0,sharpFixtures:0,balanceChecks:0};
for(let n=3;n<=10;n++)for(let k=0;k<32;k++){
 const pred=Array.from({length:n},(_,i)=>{let b=0;for(let j=0;j<i;j++)if(rng(13)<3)b|=1<<j;return b});
 for(let i=0;i<n;i++)for(let j=i-1;j>=0;j--)if(pred[i]&(1<<j))pred[i]|=pred[j];
 const a=rng(n), {I,weight,Q,tot}=solve(pred,a);stats.fixtures++;
 for(let i=0;i<I.length;i++)for(let j=0;j<i;j++){
  const [x,s]=I[i],[y,t]=I[j],c=pop(x&y),d=pop(Q^(x|y)),u=pop(x&~y),v=pop(y&~x);
  const [num,den]=frac(c,d,u,v); assert(num*s*t<=den*weight.get(x&y)*weight.get(x|y));stats.idealPairs++; 
  if(u&&v){assert(!lt([num,den],bound(n-1,u,v)));stats.msize++;}
 }
 for(let w=0;w<30;w++){
  let U=rng(1<<n)&Q,V=rng(1<<n)&Q&~U;if(!U||!V)continue;
  const [A,B,C,D]=numbers(I,U,V);const [num,den]=bound(n-1,pop(U),pop(V));
  assert(num*B*C<=den*A*D);stats.groupTables++;if(B*C>0n)stats.crossPositive++;
 }
 if(k<2 && n<9){const literal=new Map(),all=(1<<n)-1;
  function go(m,S){if(m===all){literal.set(S,(literal.get(S)||0n)+1n);stats.literal++;return;}
   for(let i=0;i<n;i++)if(!(m&(1<<i))&&!(pred[i]&~m))go(m|(1<<i),i===a?m:S);
  }go(0,0);assert.equal(literal.size,weight.size);for(const [s,w] of literal)assert.equal(w,weight.get(s));
 }
}
for(let N=2;N<=12;N++)for(let u=1;u<N;u++)for(let v=1;v<=N-u;v++){
 const c=Math.floor((N-u-v)/2),d=N-u-v-c,a=c,n=N+1;
 const pred=Array(n).fill(0);pred[a]=(1<<c)-1;
 for(let i=c+1;i<c+1+d;i++)pred[i]=(1<<(c+1))-1;
 const U=((1<<u)-1)<<(c+d+1),V=((1<<v)-1)<<(c+d+u+1);
 const [A,B,C,D]=numbers(solve(pred,a).I,U,V),[num,den]=bound(N,u,v);
 assert(B*C>0n);assert.equal(num*B*C,den*A*D);stats.sharpFixtures++;
 for(let l=0;l<=N-u-v;l++){assert(!lt(frac(l,N-u-v-l,u,v),[num,den]));stats.balanceChecks++;}
}
console.log(JSON.stringify(stats));

{const m=10,k=3;let A=0n,B=0n,D=0n;for(let j=0;j<k;j++){A+=BigInt((m-j+1)*(m-j+2));B+=BigInt((j+1)*(m-j+1));D+=BigInt((j+1)*(j+2));}
 const pred=Array.from({length:m+3},(_,i)=> i===0||i>m ? 0 : ((1<<i)-2)| (i>=k?1:0));
 assert.deepEqual(numbers(solve(pred,0).I,1<<(m+1),1<<(m+2)),[A,B,B,D]);
 assert.deepEqual([A,B,D],[332n,58n,20n]);assert(A*D<2n*B*B);
 console.log("strict factor-two counterexample reproduced");
}
