# Inward Poisson limit and a low-intensity finite-binomial region

**Status:** written proof with exact external arithmetic; not Lean-verified. The sharp derivative bound holds for the entire inward Poisson limit and in a new finite-binomial region, but these do not by themselves prove all finite-binomial cases.

## 1. Finite binomial, clipped at its midpoint

Let X~Bin(n,p), 0<p≤1/4, n≥12, q=np, and M the KL moment on the upper sign. For 0<a≤1, set σ=an and z=aD(n/2)=(σ/2)log(1/[4p(1−p)]). If q/a≥3 and z≥64/7, then 2a^(3/2)M'(1−a)<0.734<2/e. The reflected statement is identical. In particular the hypotheses hold whenever q≥3 and σ≥64.

On x from q to n/2, the variance V increases along the logit coordinate t, so D(t)=∫₀ᵗ s V(s)ds≤t²V(t)/2. This is the density comparison of [the inward tilt proof](DERIVATIVE-INWARD-TILT.md), with integral contribution at most 1/2. The product majorant as a function of x is F(aD(x))/sqrt(2πV(x)), where F(y)=y exp(−y). Its second factor is decreasing; hence positive variation is at most 1/[e sqrt(2πV(0))]. The zero extension at the clip adds no positive jump, because the product starts at zero and jumps down at the upper edge. The right-endpoint lattice argument bounds the normalized mesh error by 2sqrt(a)/[e sqrt(2πV(0))]<0.196, using V(0)/a≥3q/(4a)≥9/4.

Beyond the clip, the sum of all self-mode masses is at most 2+2sqrt(2n/π). As n≥12, sqrt(a) times this sum is <(7/3)sqrt(σ). Also z≥σ/7 by log(4/3)>2/7 from the positive atanh series. With z≥64/7, the normalized far contribution is < (14/3)sqrt(7z) z exp(−z). The last expression decreases there; at 64/7, use exp(64/7)>9200 to get <0.038. Adding yields <0.734.

## 2. Inward Poisson analogue, every rate and tilt

For Poisson mean λ>0 and integer k≥λ, set D(k)=k log(k/λ)+λ−k and m_k=exp(−k)k^k/k!, the probability of k at its own fitted mean. Then for every 0<a≤1,

    2 sqrt(a) ∑_{k≥λ} m_k F(a D(k)) ≤ 2/e.

To see this for λ/a≥8/5, use log-coordinate t=log(x/λ) on x≥λ. There dx/dt=V=x increases, D(x)=∫₀ᵗ s V(s)ds≤t²V(t)/2, and Stirling gives m_k≤1/sqrt(2πk). The same standardized integral and positive-variation argument as above applies with no upper clip. Its upper bound is 1/2+2sqrt(a)/[e sqrt(2πλ)]<0.733<2/e.

If λ≤1/150, then log(1/λ)>5 (since e<2.72 and 2.72^5<150), and for every integer k≥1, D(k)≥4k. Bound F(aD)≤(2/e)exp(−aD/2). The decreasing integral comparison gives

    ∑_{k≥1} k^(-1/2) exp(−2ak) ≤ sqrt(π/(2a)).

Multiplying by the Stirling envelope and 2sqrt(a) yields at most 2/e directly.

The remaining domain is 1/150≤λ≤8/5 and 5λ/8≤a≤1; in particular a≥1/240. For k≥2048, log(k/λ)>6 (use e<3), so D(k)≥5k and F(aD)≤(2/e)exp(−k/96). The fitted mass is at most one. The resulting normalized far tail is bounded by (4/e)exp(−2048/96)/(1−exp(−1/96)) < 194/2^21 < 0.0001. The finite core k<2048 is <0.48 by the exact replay below. Each box uses that D_k decreases in λ for k≥λ and its lower bound may be set to zero if the upper λ endpoint exceeds k. The upper F envelope uses its unimodality and the Stirling bound on self-mode mass. Integer acceptance comparisons have no floating-point uncertainty: score bounds are integers at scale 2^20, D<2^15 for every retained count, and dyadic tilt coefficients are at most 2^12. In the inner loop, numerator products are below 2^48, divisions are powers of two, and the final test squares in BigInt. Fixed-point logarithm and exponential details are as in [the outward direct proof](DERIVATIVE-OUTWARD-UNIVERSAL.md). The displayed approximate maximum is diagnostic only. Expected: 7,799 closed boxes and diagnostic maximum about 0.467297.

The scalar midpoint and Poisson checks can be reproduced with fractions:

```python
from fractions import Fraction as Q
from math import factorial
el,eu,pl=Q(2718,1000),Q(272,100),Q(157,50)
assert Q(4)/(el**2*2*pl*Q(9,4)) < Q(196,1000)**2
assert (1+Q(2,3))**2>Q(8,3) and Q(2,3)**2>Q(1,3)
assert sum(Q(64,7)**j/factorial(j) for j in range(28))>9200
assert Q(16*64,3*9200)<Q(38,1000)
assert Q(734,1000)<2/eu
assert Q(4)/(el**2*2*pl*Q(8,5))<Q(233,1000)**2
assert eu**5<150 and Q(194,2**21)<Q(1,10000)
```

```javascript
console.log((() => {
const T=1n<<48n,S=1<<20,SB=BigInt(S),B=1024n,H=4096*S,G=H/1024;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
function srt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function l12(P,Q){
 if(P<Q||P>2n*Q)throw 'log range';let a=P-Q,c=P+Q,an=a,cn=c,s=0n;
 for(let i=0n;i<16n;i++){s+=2n*T*an/((2n*i+1n)*cn);an*=a*a;cn*=c*c;}
 if(18n*T*an>=264n*cn)throw 'log tail';
 return [s,s+17n];
}
const L2=l12(2n,1n);
function log(P,Q){let j=0n;while(P>2n*Q){Q*=2n;j++;}const [a,b]=l12(P,Q);return [a+j*L2[0],b+j*L2[1]];}
const lamb=[[1n,150n]];
for(let k=-7n;k<=0n;k++)for(let j=0n;j<16n;j++){let n=16n+j,d=16n*(1n<<(-k));if(5n*n<8n*d)lamb.push([n,d]);}
lamb.push([8n,5n]);
const aa=[];for(let k=-8;k<=-1;k++)for(let j=0;j<16;j++)aa.push((16+j)*2**(k+8));aa.push(4096);
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
for(let j=0n;j<=32n*B;j++){ft.push(Number(ce(j*e*SB,B*T)));e=ce(e*E,T);}
const peak=Number(ce(1000n*SB,2718n)),wt=[0];
for(let k=1n;k<2048n;k++)wt.push(Number(srt(SB*SB*50n/(314n*k))+1n));
function row(pair){const [N,D]=pair,lo=[0],hi=[0];for(let k=1n;k<2048n;k++){
 if(k*D<N){lo.push(0);hi.push(0);continue;}
 const [l,h]=log(k*D,N);const v=(N-k*D)*T;
 lo.push(Number(fl((k*D*l+v)*SB,D*T)));
 hi.push(Number(ce((k*D*h+v)*SB,D*T)));
 }return[lo,hi];}
let prev=row(lamb[0]),boxes=0,max=0,arg=[];
for(let j=0;j+1<lamb.length;j++){
 const [N,D]=lamb[j],k0=Number(ce(N,D)),next=row(lamb[j+1]);
 for(let i=0;i+1<aa.length;i++){let a=aa[i],b=aa[i+1];
   if(8n*BigInt(b)*D<5n*N*4096n)continue;
   let sum=0;for(let k=k0;k<2048;k++){
     let L=a*Math.max(0,next[0][k]),U=b*prev[1][k],f;
     if(L>=H)f=ft[Math.min(32768,Math.floor(L/G))];
     else if(U<=H)f=ft[Math.ceil(U/G)];
     else f=peak;
     sum+=Math.ceil(f*wt[k]/S);
   }
   const Y=BigInt(sum);
   if(4n*625n*BigInt(b)*Y*Y>=144n*4096n*SB*SB)throw 'unclosed '+j+' '+i;
   const ap=2*Math.sqrt(b/4096)*sum/S;
   if(ap>max){max=ap;arg=[j,i];}boxes++;
 }
 prev=next;
}
return {boxes,max,arg};
})());
```

The limit proof is useful as a uniform analytic comparison for large n, but a quantitative transfer to finite-n counts and any uncovered endpoint regimes still need proof.
