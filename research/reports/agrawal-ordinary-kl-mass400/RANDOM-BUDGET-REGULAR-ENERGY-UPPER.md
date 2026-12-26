# A sharp regular-budget critical KL sector via weighted drift energy

Written proof, not Lean-verified or independently reviewed; no priority claim. For adapted categorical binary observations, designate success as the label of interest. At an eligible time require that its first appearance was after at least one failure, that its cumulative budget is A_t≥1, and that its count k_t≥8 A_t. Then:
- The worst eligible terminal critical contribution E[exp(D_n) 1_eligible] is exactly Θ(sqrt n log^(3/4)n), with a matching upper also at any true bounded stopping time.
- The expected eligible pathwise maximum of exp(D_t) is O(n^(3/2) log^(1/4)n).
The terminal lower is the [finite polynomial-budget construction](RANDOM-BUDGET-REGULAR-BOOST-LOWER.md): choose any fixed 0<α<β<1; all selected paths have the stated introduction order and count far exceeding their budget. The log exponent in the maximal upper is not claimed sharp. Neither theorem handles a terminal overrepresented label that appeared first, or the complementary order sectors. The event of first appearance is inherently categorical, so no fractional-observation transfer is asserted for this sector.

## Shifted two-label weighting

Fix 0<rho≤1/2. At a positive-count state let u=t−rho, r=(k−rho)/u, a=A/t and
```
W_t = exp(t) sqrt(u) · G_(1−rho)(k−1)(l−1)! / [A^(k−rho) B^l],
```
where l=t−k, B=t−A and G is the shifted rising product from the [binary crossover](RANDOM-BUDGET-CRITICAL-CROSSOVER.md). On the next step let p be its actual success probability, a'=(A+p)/(t+1), x=p/(A+p), y=(1−p)/(B+1−p), and write
```
z=(k−rho)x+l y,  P=(1−x)^(k−rho)(1−y)^l.
```
The two conditional W-ratio masses are e sqrt((u+1)/u)P times (k−rho)x and l y. Thus the normalized success probability is π=(k−rho)x/z and the total mass S=e sqrt((u+1)/u)P z. Both budgets are positive almost surely after both labels appear; impossible transitions are harmless.

Weighted AM–GM gives P≤(1−z/u)^u. The log of the resulting bound on S is
```
1+(1/2)log(1+1/u)+u log(1−z/u)+log z.
```
Its maximum at z_*=u/(u+1) is nonpositive, by the symmetric log inequality for (u+1/2)log(1+1/u). Its second derivative in z is at most −1/z². Thus for z∈[1/2,2] the log bound is at most −c(z−z_*)² uniformly for t≥2. Outside this interval it is ≤−c' by monotonicity away from z_* (which lies in a fixed compact interior interval). These estimates are valid even when u<2, by looking only at admissible z<u.

The exact identities
```
a'x+(1−a')y=1/(t+1),
z−u/(t+1)=u(r−a')(x−y),
π−r=u r(1−r)(x−y)/z,
p−a=(A+p)(B+1−p)(x−y)/t
```
are essential. In particular when r>2a and k≥5, a'≤a+1/(t+1)≤(3/4)r. With z∈[1/2,2], the identities show
```
|π−r|+|p−a| ≤ C (|z−z_*|+1/t).
```
Indeed |r−a'|≥r/4; for p−a the extra numerator factor after division by u is bounded by C a', and for π−r the numerator is at most C r. The two centering points u/(t+1) and z_* differ by O(1/t). Thus the drift of the count fraction during overrepresentation is controlled by the same deviation that kills normalized mass.

## A bound across all entries and exits from the high-ratio region

Put d_t=(r_t−2a_t)_+. We bound a squared positive part so that entering a high-ratio excursion does not require a fresh union bound. The real function v↦(v_+)² has 2-Lipschitz derivative, hence
```
d_(t+1)²−d_t² ≤ 2d_t Δ + C/t²,
Δ=(Z−r)/(u+1)−2(p−a)/(t+1),
```
where Z is the next indicator and |Δ|≤C/t. When d_t=0, or the count k<5, the difference is deterministically at most C/t². For the other states with z∈[1/2,2], use Hoeffding's lemma for Z under the Bernoulli(π) normalized branch law. For every b≥0, the log expectation of the W ratio times exp(b(d_(t+1)²−d_t²)) is at most
```
−c(z−z_*)²
 + C b d_t (|z−z_*|+1/t)/t
 + C b/t² + C b² d_t²/t²
 ≤ C' (b+b² d_t²)/t² .
```
Use the drift identity and absorb the linear term in |z−z_*| by completing the square. For z outside [1/2,2], the fixed negative log mass absorbs the worst deterministic linear perturbation if b≤c_1 t for sufficiently small universal c_1; the same final upper holds. When d_t=0 or k<5 use the deterministic estimate and S≤1.

Starting at a fixed first-success time s≥2, define inverse coefficients by b_s=c_2 s and
```
1/b_(t+1) − 1/b_t = C_3/(t+1)²  from t≥s.
```
Choose c_2 small and C_3 sufficiently large. Then b_t≈s, b_t≤c_1 t, and b_t−b_(t+1)≥C_3 b_(t+1)²/(t+1)², which absorbs the last state-dependent term above. Multiplying W_t exp(b_t d_t²) by the deterministic correction exp(−C_4 Σ_(j=s)^(t−1) b_(j+1)/(j+1)²) makes it a nonnegative supermartingale on the event of that first time. The correction remains within absolute constants. At the start d_s≤r_s≤1/(s−rho), so exp(b_s d_s²)=O(1). Hence at any bounded selection time τ≥s that is a genuine stopping time,
```
E[1_first=s W_τ exp(c s d_τ²)] ≤ C E[1_first=s W_s].
```
This uses only conditional steps and allows arbitrary extra filtration information. No assumption that the path remains overrepresented is needed.

## Spend a logarithmic introduction budget

Now choose rho=1/log(en) for large n. Denote w_s=E[1_first=s W_s]. Then w_s≤C and Σ_(s≥2) w_s≤C log(en). For verification let L_{s−1} be the forced-failure prefix likelihood, equal to the indicator of all failures before s divided by the product of their predictable probabilities (zero on impossible branches). It is a nonnegative supermartingale, not a new data-generating assumption. Conditioning on time s and using AM–GM for that product gives
```
w_s ≤ C E[L_(s−1) p_s A_s^(rho−1)].
```
Indeed the common budget denominator is B_s^(s−1); the prefix product is at most (B_(s−1)/(s−1))^(s−1)≤(B_s/(s−1))^(s−1), and the remaining e^s sqrt(s−rho)(s−2)!/(s−1)^(s−1) is bounded. At a single step the charge is ≤n^rho. For the total use the increasing budget potential V(a)=a^rho/rho: the right-endpoint rectangles satisfy p_s A_s^(rho−1)≤V(A_s)−V(A_(s−1)). Then the sum in expectation is ≤V(n) by telescoping L_t(V(n)−V(A_t)), using predictability of A_t and the supermartingale property. This is precisely why auxiliary signals do not invalidate the prefix bound.

On an eligible path, the factorial estimate and A≥1 give
```
exp(D_t)/W_t ≤ C A^(−rho) k^rho sqrt(kl/(t−rho)) ≤ C sqrt(k).
```
Also d_t≥c k/t since k≥8A and rho≤1/2. For terminal or genuine stopping with t≤n, it follows that the ratio times exp(−c s d_t²) is at most C sqrt(n) s^(-1/4), by maximizing sqrt(r_0) exp(−c s r_0²) over r_0=k/t. Apply the weighted potential bound and sum w_s s^(-1/4). Splitting at log(en) gives O(log^(3/4)(en)) because w_s≤C individually and its total is O(log(en)). This proves the terminal upper and its bounded-stopping extension; for τ<s discard that first-time contribution. The previous lower matches the deterministic terminal order.

For the eligible maximum, at fixed positive count k the right-sided KL decreases with time and budget as long as k≥A. Charge instead the first time σ_k when both K_t≥k and A_t≥1, on the event K_(σ_k)=k and the path actually has an eligible time at that count. Then σ_k is a bounded-search stopping time, no later than the evaluated time, with the same count and a smaller budget; k≥8 A_(σ_k) still holds. If no such time occurs the contribution is zero. The hit payoff ratio times exp(−c s d²) is at most C sqrt k exp(−c' s k²/n²). Sum k for O((n/sqrt s)^(3/2)), then w_s. The split at log(en) gives Σ w_s s^(-3/4)=O(log^(1/4)(en)), proving the stated maximal upper. We sum optional-hit payoffs, not an expectation at a time selected in hindsight.

## Exact shifted-state identity checks

73,500 exact rational fixtures confirm the shifted total-mass identity and empirical fraction update used above. The weighted drift and martingale estimates are analytic.

```js
let checked=0;
const mul=([a,b],[c,d])=>[a*c,b*d],sub=([a,b],[c,d])=>[a*d-b*c,b*d],add=([a,b],[c,d])=>[a*d+b*c,b*d];
const eq=([a,b],[c,d])=>a*d===b*c;
for(let t=2n;t<=50n;t++)for(let k=1n;k<t;k++)for(let F of [2n,3n,7n]){
 for(let bb of [1n,2n*t-1n,2n*t,4n*t-1n])for(let pp=0n;pp<=4n;pp++){
  const u=[F*t-1n,F], r=[F*k-1n,F*t-1n], ap=[bb+pp,4n*(t+1n)];
  const x=[pp,bb+pp], y=[4n-pp,4n*(t+1n)-bb-pp];
  const z=add(mul([F*k-1n,F],x),mul([t-k,1n],y));
  const zb=[F*t-1n,F*(t+1n)];
  if(!eq(sub(z,zb),mul(u,mul(sub(r,ap),sub(x,y)))))throw Error("shifted mass");
  const r1=[F*(k+1n)-1n,F*(t+1n)-1n];
  if(!eq(sub(r1,r),mul(sub([1n,1n],r),[F,F*(t+1n)-1n])))throw Error("fraction update");
  checked++;
 }
}
console.log({checked});
```
