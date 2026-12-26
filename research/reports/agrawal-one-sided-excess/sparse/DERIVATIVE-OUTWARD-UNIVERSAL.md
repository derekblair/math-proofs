# Universal sharp derivative bound on the outward sign

**Status:** written analytic reductions and exact external certificates, not Lean-verified. This covers the outward sign for every positive integer sample size and every tilt; the opposite sign at low intensity is still open.

For X~Bin(n,p), 1/2≤p<1, and the upper-side signed KL moment M, the sharp inequality 2a^(3/2) M'(1−a) ≤ 2/e holds for every 0<a≤1. By reflection it also holds on the lower side when 0<p≤1/2. The case p=1 has zero derivative if interpreted by the degenerate law. The [two small-count certificates](DERIVATIVE-32-FAILURE-COVER.md) handle q=n(1−p)≤32; [both-sign large-intensity bounds](DERIVATIVE-BOTH-SIGNS-512.md) handle q≥512. For the intermediate q range, the outward-tilt argument already handles τ=aq≤1/2, so it suffices to cover 32≤q≤512 and 1/2≤τ≤q.

## Direct, finite, continuous-parameter envelope

Use ρ=q/n∈[0,1/2], y=k/q for the failure count k, and normalized score aD_k=τ dρ(y), with dρ as in [the outward integral](DERIVATIVE-OUTWARD-COMPACT.md). The map dρ(y) is decreasing in y and increasing in ρ. Every eligible k satisfies 0≤k≤q. Its summand in the scaled derivative is 2sqrt(τ/q) · M_k · F(τ dρ(k/q)), where F(z)=z exp(−z), and M_k is the self-mode probability at count k. For k=0, M_0=1. For k≥1 Stirling yields

    M_k ≤ [2π k (1−kρ/q)]^(-1/2).

Given a closed box q∈[A,C], ρ∈[ρₗ,ρᵤ], τ∈[tₗ,tᵤ] with τ≤q, include k=0,…,floor(C). For each k the true argument to F lies between tₗ dρₗ(k/A) and tᵤ dρᵤ(k/C), treating the lower value as zero when k>A. The upper mass estimate uses ρᵤ and q=max(k,A) because only eligible terms need to be bounded. The exterior scale uses sqrt(min(1,tᵤ/A)). Allowing counts that are ineligible at some q only adds nonnegative bounds, and equality k=q has zero score. Thus the cover is valid without imposing that ρ/q be the reciprocal of an integer.

## Exact box verification

Use 32 q blocks per octave from 32 to 512, 32 ρ blocks from 0 to 1/2, and 32 τ blocks per octave from 1/2 to 512. Truncate τ at the box's q upper endpoint, because τ≤q. The replay checks the entire bound, including count zero, at strictly below 0.73 in 1,050,624 exact boxes. Since e<2.72, this implies the desired strict improvement in this region.

The atanh log enclosures use 16 terms at scale 2^48 with exact geometric tail checks and dyadic scaling. The scores are then rounded out to scale 2^24. The exponential recurrence bounds exp(−1/1024) from above using 1−1/1024+(1/1024)^2/2. Outside score 32 the upper bound at 32 suffices by monotonicity. Integer square roots and π>157/50 bound the masses from above. The final acceptance comparison is integer after squaring.

**Exact Number arithmetic in the inner loop.** All finite sums and products before the final BigInt conversion are integers: τ endpoints have denominator 64, the other quantities have denominator 2^24, and the lookup denominators and product rounding divisions are powers of two. The score is at most 2 and each mass/F envelope is at most one (including rounding); thus the product of endpoint coefficients is below 2^40, each mass/F numerator product at most 2^48, and the row sum below 2^34. These are below the exact integer range of IEEE binary64. The only floating-point square root is the diagnostic after the BigInt acceptance test.

Run the following with Node.js. Expected diagnostic maximum about 0.720687; minimum exact squared-comparison slack 326531429223650327552. This is an external arithmetic certificate, not a kernel replay.

```javascript
console.log((() => {
const T=1n<<48n,S=1<<24,SB=BigInt(S),B=1024n,H=64*S,G=H/1024;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
function srt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function l12(P,Q){
 if(P<Q||P>2n*Q)throw 'log range';let a=P-Q,c=P+Q,an=a,cn=c,s=0n;
 for(let i=0n;i<16n;i++){s+=2n*T*an/((2n*i+1n)*cn);an*=a*a;cn*=c*c;}
 if(18n*T*an>=264n*cn)throw 'log tail';
 return [s,s+17n];
}
const L2=l12(2n,1n);
function lpos(P,Q){let j=0n;while(P>2n*Q){Q*=2n;j++;}const [a,b]=l12(P,Q);return [a+j*L2[0],b+j*L2[1]];}
const q=[];for(let k=5;k<=8;k++)for(let j=0;j<32;j++)q.push((32+j)*2**(k-5));q.push(512);
const tt=[];for(let k=-1;k<=8;k++)for(let j=0;j<32;j++)tt.push((32+j)*2**(k+1));tt.push(512*64);
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
for(let j=0n;j<=32n*B;j++){ft.push(Number(ce(j*e*SB,B*T)));e=ce(e*E,T);}
const peak=Number(ce(1000n*SB,2718n));
const cache=new Map();
function ylog(q){if(cache.has(q))return cache.get(q);const Q=BigInt(q),row=[];for(let k=0n;k<=Q;k++){if(k===0n){row.push([0n,0n]);continue;}const [a,b]=lpos(Q,k);row.push([-k*b,-k*a]);}cache.set(q,row);return row;}
function scores(q,j){
 const Q=BigInt(q),J=BigInt(j),y=ylog(q);let low=[],high=[];
 for(let k=0n;k<=Q;k++){
   if(k===Q){low.push(0);high.push(0);continue;}
   let z0,z1;const [a,b]=y[Number(k)];
   if(j===0){z0=fl(((Q-k)*T+a)*SB,Q*T);z1=ce(((Q-k)*T+b)*SB,Q*T);}
   else{const P=64n*Q-J*k,[l,u]=l12(P,(64n-J)*Q);z0=fl((J*a+P*l)*SB,J*Q*T);z1=ce((J*b+P*u)*SB,J*Q*T);}
   low.push(Number(z0<0n?0n:z0));high.push(Number(z1));
 }
 return[low,high];
}
let count=0, max=0, arg=[],minSlack=null, previous=Array.from({length:33},(_,j)=>scores(q[0],j));
for(let i=0;i+1<q.length;i++){
 const A=q[i],C=q[i+1],next=Array.from({length:33},(_,j)=>scores(C,j)), P=BigInt(A), limit=64*A;
 for(let j=0;j<32;j++){
  const JL=BigInt(j+1),lo=previous[j][0],hi=next[j+1][1],w=[S];
  for(let k=1n;k<=BigInt(C);k++){const m=P>k?P:k;w.push(Number(srt(SB*SB*50n*64n*m/(314n*k*(64n*m-k*JL)))+1n));}
  for(let l=0;l+1<tt.length&&tt[l]<64*C;l++){
   const a=tt[l],b=Math.min(tt[l+1],64*C);let sum=0;
   for(let k=0;k<=C;k++){const L=k<=A?a*lo[k]:0,U=b*hi[k];let f;
      if(L>=H)f=ft[Math.min(32768,Math.floor(L/G))];
      else if(U<=H)f=ft[Math.ceil(U/G)];
      else f=peak;
      sum+=Math.ceil(f*w[k]/S);
   }
   const M=BigInt(Math.min(b,limit)),Y=BigInt(sum);
   const slack=5329n*BigInt(limit)*SB*SB-40000n*M*Y*Y;
   if(slack<=0n)throw Error('unclosed box '+i+' '+j+' '+l+' '+(2*Math.sqrt(Number(M)/limit)*sum/S));
   if(minSlack===null||slack<minSlack)minSlack=slack;
   let ap=2*Math.sqrt(Number(M)/limit)*sum/S;
   if(ap>max){max=ap;arg=[i,j,l,A,C,a/64,b/64];}count++;
  }
 }
 previous=next;cache.delete(A);
}
return {count,max,arg,minSlack:minSlack.toString()};
})());
```
