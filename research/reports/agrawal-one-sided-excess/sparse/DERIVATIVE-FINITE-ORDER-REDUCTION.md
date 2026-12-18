# The sharp derivative inequality for all large binomial sample sizes

**Status:** written proof and exact external arithmetic, not Lean-verified. For every n≥2^20, every 0<p<1, and every 0<a≤1, both signed binomial KL moments satisfy 2a^(3/2)M'(1−a)≤2/e. The global conjecture is therefore reduced to n<2^20. This is a finite bound on sample sizes, not yet a finite discretization of the remaining p and a.

The [outward sign](DERIVATIVE-OUTWARD-UNIVERSAL.md) is already unrestricted, so by reflection it suffices to handle the upper sign when p≤1/2. [Both signs](DERIVATIVE-BOTH-SIGNS-512.md) are known for q=np≥512. Assume henceforth q<512 and n≥2^20, so p≤1/4. Put σ=an.

* If σ≤1/4, the all-support self-mode sum estimate S≤2+2sqrt(2n/π) in the [inward tilt proof](DERIVATIVE-INWARD-TILT.md) gives sqrt(a)S≤sqrt(σ)(1/16+5/3)<1.
* If 1/4≤σ≤288, the [compact inward proof](DERIVATIVE-INWARD-COMPACT.md) uses only n≥600,000 for the lattice+endpoint error, not q≥300,000 separately. It thus applies for p≥2^(-96) here. The complementary p≤exp(−64) is proved directly in the [inward tilt note](DERIVATIVE-INWARD-TILT.md) with no lower bound on q. These p ranges overlap.
* If σ≥64 and q/a≥3, the [midpoint argument](DERIVATIVE-POISSON-INWARD.md) applies, since z=aD(n/2)≥σ/7 and n≥12. This includes all q≥3 for σ≥64.

Only σ>288 with q<3 and a≥q/3 remains after these reductions. The next two arguments actually work from σ≥64 for the tiny-q part and with no extra σ condition for the direct finite-prefix part.

## Tiny intensity: q≤1/192

The Poisson lower bound D_bin(k)≥D_P(k)=k log(k/q)+q−k holds for k≥q, including the upper endpoint by continuity. This follows by integrating the second derivative inequality D_bin''(x)−D_P''(x)=1/(n−x) starting from q, where the two functions and their slopes agree. Because log(192)>21/4, we have D_P(k)≥(17/4)k for every integer k≥1.

For k≤n/32, use the Stirling self-mode bound `[2π(31/32)k]^(-1/2)` and F(z)=z exp(−z)≤(2/e)exp(−z/2). Integrating the decreasing k^(-1/2) exp(−(17a/8)k) kernel yields the normalized upper bound 4/[e sqrt((31/32)(17/4))]<0.726. Count zero is not in the inward sign. For k>n/32, k/q>2^15·192>3^14, so D_P(k)>13k. At σ≥64 put z=13σ/32≥26. Use the bound sqrt(a)S<(7/3)sqrt(σ) and decreasing F (on z≥1). The contribution is bounded by (14/3)sqrt(σ) z exp(−z). It decreases in σ here, so at σ=64 the upper bound is (14/3)·8·26/2^26<0.0001. Thus this part is also strictly below 2/e.

## Direct prefix: q∈[1/192,3] and a≥q/3

Now a≥1/576. For k≥4096, log(k/q)>6 (use e<3 and 4096/3>3^6), so D_bin(k)≥5k. The self-mode mass is at most one, and F(aD)≤(2/e)exp(−5k/1152). Summing the normalized tail, including the all-success endpoint if applicable, yields

    (4/e) exp(−5·4096/1152) / (1−exp(−5/1152))
      < 2 (1157/5) / 2^17 < 0.004.

For k<4096, write N=2^20. Integrating the exact second-derivative difference also bounds the correction from above by k²/[2(N−k)]. Stirling supplies the mass bound `[2π k(1−k/N)]^(-1/2)`. On each q interval, D_P(k) decreases with q for k≥q; when the upper q endpoint exceeds k use lower score zero for that term. Add the finite-n upper correction to the Poisson upper score before bounding F. The exact replay below gives a normalized prefix contribution <0.6 over the closed domain, with the remaining tail bounded separately above. It admits boxes touching a=q/3 and conservatively covers their entirety. The proof uses fixed-point bounds as in the Poisson certificate. Here D upper bounds for retained scores are <2^16 (for example log(4096·192)<14), scaled by 2^20; the integer tilt multipliers are at most 2^14; the inner products are exact binary64 integers and power-of-two divisions, and each final comparison is squared in BigInt. The printed approximate maximum is diagnostic only.

Expected Node.js output: 9,737 exact boxes, approximate maximum 0.487900.

```javascript
console.log((() => {
const T=1n<<48n,S=1<<20,SB=BigInt(S),B=1024n,H=16384*S,G=H/1024,NN=1n<<20n;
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
const lamb=[[1n,192n]];
for(let k=-7n;k<=1n;k++)for(let j=0n;j<16n;j++){let n=16n+j,d=16n;if(k<0n)d*=1n<<(-k);else n*=1n<<k;if(n<3n*d)lamb.push([n,d]);}
lamb.push([3n,1n]);
const aa=[];for(let k=-10;k<=-1;k++)for(let j=0;j<16;j++)aa.push((16+j)*2**(k+10));aa.push(16384);
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
for(let j=0n;j<=32n*B;j++){ft.push(Number(ce(j*e*SB,B*T)));e=ce(e*E,T);}
const peak=Number(ce(1000n*SB,2718n)),wt=[0];
for(let k=1n;k<4096n;k++)wt.push(Number(srt(SB*SB*50n*NN/(314n*k*(NN-k)))+1n));
function row(pair){const [N,D]=pair,lo=[0],hi=[0];for(let k=1n;k<4096n;k++){
 if(k*D<N){lo.push(0);hi.push(0);continue;}
 const [l,h]=log(k*D,N);const v=(N-k*D)*T;
 lo.push(Number(fl((k*D*l+v)*SB,D*T)));
 hi.push(Number(ce((k*D*h+v)*SB,D*T)+ce(k*k*SB,2n*(NN-k))));
 }return[lo,hi];}
let prev=row(lamb[0]),boxes=0,max=0,arg=[];
for(let j=0;j+1<lamb.length;j++){
 const [N,D]=lamb[j],k0=Number(ce(N,D)),next=row(lamb[j+1]);
 for(let i=0;i+1<aa.length;i++){let a=aa[i],b=aa[i+1];
   if(3n*BigInt(b)*D<N*16384n)continue;
   let sum=0;for(let k=k0;k<4096;k++){
     let L=a*Math.max(0,next[0][k]),U=b*prev[1][k],f;
     if(L>=H)f=ft[Math.min(32768,Math.floor(L/G))];
     else if(U<=H)f=ft[Math.ceil(U/G)];
     else f=peak;
     sum+=Math.ceil(f*wt[k]/S);
   }
   const Y=BigInt(sum);
   if(4n*25n*BigInt(b)*Y*Y>=9n*16384n*SB*SB)throw 'unclosed '+j+' '+i;
   const ap=2*Math.sqrt(b/16384)*sum/S;
   if(ap>max){max=ap;arg=[j,i];}boxes++;
 }
 prev=next;
}
return {boxes,max,arg};
})());
```

No priority claim. Exact scalar margins use 2718/1000<e<272/100 and π>157/50. The remaining finite-size inward problem includes continuous q near zero and should not be reported closed without a uniform argument there.

## Global compactification of the remaining finite orders

The inward sign satisfies the cap for **all n and a when q≤exp(−34)**. This is independent of the large-n estimates above. Write β=log(1/q)−1≥33, so D(k)≥βk for every k≥1. For k≤n/2 use the mass bound 1/sqrt(πk) and F(aD)≤(2/e) exp(−aβ k/2). Its scaled contribution is at most 4sqrt(2)/(e sqrt(β)) after a decreasing integral comparison.

For k>n/2, the mass sum is at most 1+sqrt(2n/π), and the argument s=aD(k) is at least z=βan/2. Multiplying by sqrt(z) gives sqrt(z)F(s)≤sqrt(s)F(s)≤(3/2)^(3/2) exp(−3/2) by elementary differentiation. Thus the scaled contribution on this half is at most 2(1+sqrt(2/π))sqrt(2/β)(3/2)^(3/2) exp(−3/2). Multiplying the combined bound by e/2 leaves

    [2sqrt(2) + (1+sqrt(2/π))·(3sqrt(3)/2)·exp(−1/2)] / sqrt(β) < 1.

Indeed the numerator is below 283/100 + (11/6)(13/5)(61/100) = 17213/3000, whose square is below 33. The elementwise bounds follow by squaring, using π>3 and e>2718/1000.

Also an≤1/16 gives the cap for every n: sqrt(a)S≤sqrt(an)(2/sqrt(n)+2sqrt(2/π))<1. Hence the unrestricted assertion now reduces to the following bounded closed search domain, with the stated cuts allowed to overlap:

    inward upper sign only;
    integers 1≤n<2^20;
    exp(−34)≤q≤min(512,n/2);
    1/(16n)≤a≤1.

For a rational box start, q≥2^(-50) overlaps the excluded tiny-q region, since 50 log 2>34; use additional positive atanh terms beyond the first to see log 2>17/25. This domain is only a reduction. A compact real domain is not an exact finite cover until its remaining inequalities are certified; any equality cases need separate treatment.
