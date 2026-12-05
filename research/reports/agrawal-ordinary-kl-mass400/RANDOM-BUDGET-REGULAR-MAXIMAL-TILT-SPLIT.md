# A smaller logarithmic gap in the binary running maximum

Written proof, not Lean-verified or independently reviewed; no priority claim. Put T=(1−s)^−1, L=log(en), and let H(n,s) be the supremum of E exp(s max D_t) over adapted binary observations in [0,1]. Uniformly for L²≤T≤n,
```
c T^(3/2) log(en/T) ≤ H(n,s)
                    ≤ C T^(3/2) [log(en/T) + L^(1/4)].
```
The lower bound is the [fair-coin crossing construction](RANDOM-BUDGET-FAIR-COIN-MAXIMAL.md). This reduces the prior additive square root of L to its fourth root, giving a sharp order whenever log(en/T)≥L^(1/4). The full order closer to T=n remains open. The new ingredient is to use the tilt grid only up to sqrt(L) and switch from time to count-hit charges for the remaining large tilts.

## Setup and low-tilt shell

It suffices to prove the upper for categorical observations. Write k,l=t−k for observed counts, A,B=t−A for predictable budgets. At regular times both budgets are at least one. For a mixed word orient the label names so k/A≥l/B and let λ=log(kB/(lA))≥0, the maximizing relative logit for this orientation. Reflect as needed, and always include both signs in a deterministic tilt grid. Write W for the second-label shifted weight in [the regular critical proof](RANDOM-BUDGET-REGULAR-CRITICAL-SHARP.md). In particular its initial masses w_j, separately for each first-label orientation, sum to O(L), it is a nonnegative supermartingale after introduction on each such branch, and exp(D_t)/W_t≤C sqrt(min(k,l)) at regular times.

Choose R=max(log 128,sqrt L). For score shells [x,x+1) with x≥1 and 0≤λ≤R, take the [fair-coin report's adaptive grid](RANDOM-BUDGET-FAIR-COIN-MAXIMAL.md) restricted to this tilt interval. The geometric part below one starts no lower than sqrt(8x/n) and costs O(sqrt(x+1)(1+log⁺(n/(x+1)))); the square-root part above one costs O(sqrt(x+1) sqrt R). Include the right endpoint R and use the same downward rounding and loss bound. Each logit gives a fixed nonnegative likelihood-ratio martingale, so Ville and the shell sum give a tail bound C sqrt(x+1)(1+log⁺(n/(x+1))+sqrt R) exp(−x) for the maximum across these times. In detail, at a hit in a higher integer shell the appropriate grid is for that shell, and summing their exponentially decaying bounds preserves the displayed order. Tail integration bounded by the exponential density on scale T gives O(T^(3/2)(log(en/T)+sqrt R)) for 2≤T≤n; under the scaled integral the extra log⁺(T/(x+1)) is integrable. The bound does not union over times.

## Large tilt with no large count-to-budget ratio

Suppose λ≥R and k/A<8. Set a=A/t, q=k/t and v=exp(−λ/2). If q≤1/2 then q/a=e^λ(1−q)/(1−a)≥64, a contradiction. Thus a>1/16. In the exponential family obtained by tilting a, the underrepresented fraction is
```
u(v) = c v²/(1+c v²),  c=(1−a)/a.
```
At the ideal tilt l/B=u(v)/(1−a)≤16 exp(−λ)≤1/8. Since (t−l)log((t−l)/(t−B))≥B−l, the score satisfies D_t≥B(1−l/B+(l/B)log(l/B))≥B/2. On a score shell [x,x+1), B≤2(x+1).

Round v upward to a positive v'≤1 at distance at most 1/sqrt(x+1), using a uniform grid in [0,1] that includes 1 and reflects both orientations. This costs O(sqrt(x+1)) vectors. The exact dual loss is t KL(Bernoulli(u(v)) || Bernoulli(u(v'))). By log y≤y−1, it is at most the corresponding Pearson divergence times t, which equals
```
t c (v'^2−v²)^2 / [v'^2 (1+c v²)^2]
    ≤ 64 B (v'−v)^2.
```
This stays bounded on the shell even as λ grows arbitrarily large. The same Ville and tail integration argument yields O(T^(3/2)) for this part. For constant words use, for each label, the nonnegative forced-prefix martingale (or supermartingale at zero probability), which multiplies by the indicator of the next designated label divided by its conditional probability. On the constant path AM–GM gives e^{D_t}≤∏_i p_i^(-1), where p_i are that label's predictable probabilities. All such prefixes of positive probability have p_i>0. Ville directly yields P(max on either constant word≥x)≤2e^−x, and its integrated contribution is O(T).

## Large ratio for the empirical minority

Now k≥8A, λ≥R, and k≤t/2. For each k, charge the first stopping time whose rare count is at least k, both budgets are regular, and time is at least 2k, with horizon n. On every path that has an evaluated eligible time of exactly count k the charged time precedes that time and already has exactly k successes, by monotonicity. At fixed k and A<k the score decreases in t and A; so does λ=log(k(t−A)/((t−k)A)). The latter follows since (t−A)/(t−k)=1+(k−A)/(t−k). The charged time therefore still has k≥8A and λ≥R. Payoff is no smaller there. We bound the expectation at each stopping time restricted only to the event that its actual state meets these charge conditions, which is measurable there; no event about a future maximum is needed.

At that hit B/l≤2 and hence log(k/A)≥λ−log 2. The complementary term l log(l/B)≥l−B=A−k, so D_t≥k(λ−log 2−1)≥kR/2. Optional sampling of W after each first introduction and summing the w_j gives, over all count hits for both candidate labels,
```
C L Σ_(k≥1) sqrt(k) exp(−kR/(2T)) ≤ C L (T/R)^(3/2).
```
The last inequality follows by integral comparison for T/R≥1, and the geometric bound when T/R<1. Since L/R^(3/2)≤L^(1/4), this is the desired scale.

## Large ratio for the empirical majority

For k≥t/2 and k≥8A, D_t≥k(log 8−1)≥ct. The [regular maximal energy proof](RANDOM-BUDGET-REGULAR-MAXIMAL-ENERGY.md) gives total critical contribution O(sqrt(t)) at each deterministic t over these majority sectors. Specifically, for either orientation the sum over introduction times j converges after multiplying w_j either by exp(−c sqrt j), or by j^(−1/4) with the stronger initial cap O(1/j). Replacing the horizon n by t in the pointwise payoff bound gives the displayed sqrt(t) factor; the energy estimates do not depend on the horizon. Multiply by exp(−ct/T) and sum over t for O(T^(3/2)). This needs no further loss from the tilt cutoff.

Finally the [sparse profile](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md) contributes at most O(T^(3/2)); adding all nonnegative sector maxima is an upper bound. Apply conditional vertex rounding only to the full untruncated convex maximal payoff to obtain the assertion for adapted observations in [0,1].

## Exact auxiliary replay

The proof of the Pearson inequality is scalar algebra. This checks its cross-multiplied form on 901,530 rational fixtures, including the one-sided endpoint.

```js
let checked=0;
for(let a=1n;a<=70n;a++)for(let b=1n;b<=70n;b++)
 for(let u=0n;u<=18n;u++)for(let v=(u===0n?1n:u);v<=18n;v++){
  if(16n*a<b+a)continue;
  const den=324n*a+b*u*u;
  if(b*(v*v-u*u)**2n*(a+b)*324n**2n*a
      >64n*b*(v-u)**2n*v*v*den*den)throw Error("Pearson bound");
  checked++;
 }
console.log({checked});
```
