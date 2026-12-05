import assert from 'node:assert/strict';
const signs=x=>x>0n?1:x<0n?-1:0;
const power=(x,n)=>Array.from({length:n+1},(_,i)=>x**BigInt(i));
let cases=0,positions=0,flatCases=0,signVariants=0;
for(const [p,q] of [[1n,2n],[-1n,2n],[-2n,3n],[4n,5n],[-4n,5n]]){
 const mag=p<0n?-p:p;
 let K=1;while(32n*mag**BigInt(K)>=q**BigInt(K))K++;
 const P=power(p,130),Q=power(q,130);
 for(let L=2*K+3;L<=130;L+=7)for(const x of [-7n,-1n,0n,4n,7n])for(const y of [-7n,-3n,0n,1n,7n])
 for(const B of [-3n,-1n,0n,2n])for(const C of [-2n,0n,1n,3n])for(const D of [-16n,0n,15n]){
  // u=x/7*(p/q)^i, v=y/7*(p/q)^(L-i), scaled by 49*q^L.
  const H=i=>7n*(B*x*P[i]*Q[L-i]+C*y*P[L-i]*Q[i])+D*x*y*P[L];
  for(const parity of [0,1]){
   let low=K+((parity-(K%2)+2)%2),hi=L-K-(((L-K)%2-parity+2)%2);
   if(low>hi)continue;
   const ending=[signs(H(low)),signs(H(hi))];
   let plus=false,minus=false,zero=false;
   for(let i=low;i<=hi;i+=2){const z=signs(H(i));plus||=z>0;minus||=z<0;zero||=z===0;positions++;}
   assert.equal(plus,ending.includes(1));assert.equal(minus,ending.includes(-1));
   // Equality alone may require an interior test; inclusive threshold existence does not.
   assert.equal(minus||zero,ending.some(j=>j<=0));
   assert.equal(plus||zero,ending.some(j=>j>=0));
   if(plus&&minus&&zero)signVariants++;
   if(!plus&&!minus)flatCases++;
   cases++;
  }
 }
}
console.log({cases,positions,flatCases,signVariants});
