# Direct rare-crossing bounds extend the binary hindsight crossover

Written proof, not Lean-verified or independently reviewed; no priority claim. For iid fair coin flips let D_t=t KL(K_t/t || 1/2). For absolute c,C>0 and every 1≤x≤c n, the one-sided crossing probability obeys
```
P(∃t≤n: K_t≥t/2, D_t≥x)
 ≥ C^(-1) min(1,sqrt(x) log(en/x) exp(−x)).
```
This is a direct binomial proof, with no Gaussian coupling or moving-rate approximation. It yields the full adaptive worst-case hindsight lower Ω(T^(3/2) log(en/T)) throughout L²≤T≤n, where T=(1−s)^−1 and L=log(en). A refined adaptive upper in this interval is
```
O(T^(3/2) (log(en/T)+sqrt L)).
```
Thus the rate is exact uniformly whenever log(en/T)≥sqrt L, in particular on L²≤T≤n^(1−ε) for any fixed ε>0 and sufficiently large n. This extends the [preceding sharp range](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md) beyond L². The remaining full intermediate region near and above n is not closed.

## Fair-coin deviation curve and one-time weights

Write S_t=K_t−t/2 and I(p)=KL(1/2+p || 1/2). For real t≥C_0 x, define b_t=t p_t with I(p_t)=x/t. Choose C_0 large enough that p_t≤1/32. On this range I''(p)=4/(1−4p²) is between 4 and 5, so I(p)≈p² and θ_t=I'(p_t)≈p_t≈sqrt(x/t). Implicit differentiation gives b'_t=p_t−I(p_t)/I'(p_t), bounded above and below by absolute positive multiples of p_t. In particular
```
b_u−b_t ≍ sqrt(x)(sqrt u−sqrt t)  for u>t≥C_0 x.
```

Put p_x=exp(−x)/sqrt(x). There are uniform constants such that
```
P(S_t≥b_t) ≍ p_x,
P(S_t≥b_t+v) ≤ C p_x exp(−c θ_t v)  for v≥0.
```
Indeed the binomial mass at k=ceil(t/2+b_t) is Θ(t^(-1/2) exp(−x)) by the elementary factorial bound or Stirling; the integer rounding changes the exponent by O(1). Above k the adjacent mass ratios (t−k−j)/(k+j+1) are at most exp(−θ_t), giving the geometric tail and overshoot upper. For the lower sum the first c/θ_t further values, including the initial value: throughout them the parameter stays away from endpoints and the additional rate exponent is bounded, because the shift is O(1/θ_t), tθ_t²≈x≥1 and I'' is bounded in a fixed larger interval. Hence the tail includes Ω(1/θ_t) comparable masses. The same upper estimate for a centered fair sum of h steps at threshold w with 0<w≤h/8 and h I(w/h) bounded below by a positive constant has prefactor O(1/(sqrt h I'(w/h))) times exp(−h I(w/h)); the proof is the same ratio argument.

## Pair estimates on a logarithmic time grid

For t<u set d=b_u−b_t. If both exceedances occur, either S_t≥b_t+d/2 or the independent increment S_u−S_t≥d/2. The latter probability can be multiplied by P(S_t≥b_t). The overshoot estimate and Hoeffding thus give
```
P(S_t≥b_t,S_u≥b_u)
 ≤ C p_x exp(−c x min(log(u/t),1)).
```
Indeed θ_t d≥c x(sqrt(u/t)−1) and d²/(u−t)≥c x(sqrt(u/t)−1)/(sqrt(u/t)+1).

For widely separated times u/t≥C_1(1+x)² there is the stronger product bound C p_x². To see it, first consider a prior value v=S_t in [b_t,b_u/2]. With h=u−t and w=b_u−v, h≥u/2, w≥b_u/2, and the binomial upper just given has prefactor O(x^(-1/2)). Convexity and the perspective inequality imply
```
h I((b_u−v)/h) ≥ u I((b_u−v)/u) ≥ x−θ_u v.
```
The first comparison is I(α z)≤α I(z) for α=h/u and I(0)=0; arguments are in the nondegenerate interval because p_u≤1/32. Integrating this conditional tail gives at most C p_x E[exp(θ_u S_t) 1_{S_t≥b_t}]. The overshoot bound above implies E[exp(θ_u S_t) 1_{S_t≥b_t}]≤C p_x exp(θ_u b_t) when θ_u≤c θ_t/2. Both this condition and θ_u b_t=O(x sqrt(t/u))=O(1) hold with sufficiently large C_1. The omitted part S_t>b_u/2 is at most C p_x exp(−c θ_t b_u) by the same overshoot inequality, using b_t≤b_u/4 in the far region. Here θ_t b_u≥c x sqrt(u/t) can be made ≥2x after the absolute multiplier in the exponent by choosing C_1 large, so the term is O(p_x²).

Let t_i=ceil(C_0 x exp(i/x)), with i from zero up to floor(x log(n/(2C_0x))). Require x≤n/(4C_0). The grid has M≈x log(en/x) times and logarithmic gaps for lag l are within absolute factors of l/x. Integer rounding changes each log by at most 1/(C_0 x), so these comparisons hold even for adjacent sites. Count exceedances on the grid. Its mean is Θ(M p_x). For each site, the sum of joint probabilities with lag log-ratio at most one is O(p_x), a geometric series by the first pair estimate. The middle lags, up to log(C_1(1+x)²), cost O(p_x x log(e+x) exp(−c x))=O(p_x). The far pairs collectively cost O(M² p_x²). Therefore the second moment is O(M p_x+(M p_x)²); Cauchy–Schwarz yields a crossing probability at least c min(1,M p_x), as claimed.

## Adaptive upper with the same shrinking small-tilt interval

Restrict to times with A_t,t−A_t≥1. On a score shell [x,x+1), relative optimized logits are bounded by 2 log n. A finite nonzero ideal |λ|≤1 must be at least sqrt(8x/n): the dual F satisfies F(0)=0, F'(λ)=0 at the optimum and |F''|≤t/4, so F(λ)≤t λ²/8. The rounding proof in the [categorical crossover](RANDOM-BUDGET-CATEGORICAL-CROSSOVER.md) uses a geometric grid on [sqrt(8x/n),1] with ratio 1+O(1/sqrt(x+1)) and a square-root grid above 1. Include signs, endpoints and the zero-count endpoint tilts. If the lower cutoff exceeds one the small band is empty. Its cardinality is
```
O(sqrt(x+1) [1+log^+(n/(x+1))+sqrt L]).
```
Round down with the same bounded loss: the logarithmic interval supplies the log term, the square-root spacing up to 2 log n gives sqrt L, and the zero-count cutoff uses ±2 log n. Each fixed-vector exponential dual is dominated at every time by its predictable likelihood-ratio martingale, so Ville bounds the shell hit. Sum over higher shells; the log term is nonincreasing and the root grows polynomially. The regular maximal tail is bounded by this same expression times C exp(−x).

For 2≤T≤n, integrate s exp(sx) against that bound. Substituting x+1 on scale T and using log^+(n/(x+1))≤log^+(n/T)+log^+(T/(x+1)) gives O(T^(3/2)(log(en/T)+sqrt L)). The integral of sqrt(y) log^+(1/y) against an exponential density is finite. The exact [sparse maximal profile](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md) costs at most O(T^(3/2)) in this range, and the split maximum of nonnegative payoffs is at most their sum. Apply conditional vertex rounding to the untruncated maximum for general bounded observations. No convexity of truncated or threshold payoffs is needed.

For the lower, integrate the fair-coin crossing over x between T and 2T when L²≤T≤c n/2. In this range the displayed min is its second branch and exp(−x/T) is bounded below, giving c T^(3/2) log(en/T). For T between c n/2 and n, monotonicity gives c' n^(3/2), equivalent to the desired expression on this constant-factor interval. These estimates give the asserted range. They also show that no use of adaptivity is required for this contribution to the hindsight maximum.

## Exact coefficient controls

3,109,085 adjacent binomial tail-ratio inequalities and 20,880 bridge coefficient identities were independently checked in integer arithmetic. The pair bounds and second moment remain analytic.

```js
let ratios=0,bridge=0;
for(let t=2;t<=420;t++)for(let k=Math.ceil(t/2);k<t;k++)
 for(let j=0;j<t-k;j++){
  if((t-k-j)*(k+1)>(t-k)*(k+j+1))throw Error("tail ratio");
  ratios++;
 }
function row(t){let x=[1n];for(let k=1;k<=t;k++)x.push(x[k-1]*BigInt(t-k+1)/BigInt(k));return x}
for(let t=1;t<=24;t++)for(let h=1;h<=30;h++){
 let a=row(t),b=row(h),c=row(t+h);
 for(let k=0;k<=t+h;k++){
   let v=0n;for(let w=Math.max(0,k-h);w<=Math.min(k,t);w++)v+=a[w]*b[k-w];
   if(v!==c[k])throw Error("fair bridge decomposition");
   bridge++;
 }
}
console.log({ratios,bridge});
```
