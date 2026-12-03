# A Gaussian continued-fraction search for the square-first slice

**Theorem.** Given a binary cutoff X, find the least positive t with t²+1 cubefull and t²+1≤X, or certify none, in deterministic soft-O(X^(1/6)) bit time and polylogarithmic working space. This is the perfect-square slice of the forward orientation in [Erdős #366](https://www.erdosproblems.com/366), not the full problem or the reverse orientation. In the same finite least-or-none model, the [unrestricted algorithm](MIXED-LATTICE.md) has exponent 159/482; a scan over the cubefull endpoint has exponent 1/3. These are algorithm comparisons, not measured wall-clock claims.

## 1. Gaussian factorization and the largest factor

An odd t has v₂(t²+1)=1. For even t the Gaussian integers t+i and t−i are coprime: a common prime divides 2i, and 1+i does not divide t+i. An inert rational prime cannot divide t+i because its imaginary part is 1. For a split rational prime, only one of its two conjugate Gaussian primes can divide t+i; it has exactly the valuation of the rational prime in t²+1. Thus the target condition is equivalent to the existence of a representation

```
t+i = ε α³ β⁴ γ⁵
```

with a unit ε and nonzero Gaussian integers α, β, γ. This follows by taking the Gaussian prime factorization, putting residues 1 and 2 modulo 3 into β⁴ and γ⁵ respectively, and absorbing the multiple of three into α³. Conversely, every norm of such a product is cubefull, without squarefree or coprimality tests on the three factors. For Gaussian unique factorization and rational-prime splitting see [Conrad's notes](https://old.mccme.ru/dubna/2017/notes/kconrad-Zinotes.pdf).

Choose the free factor to have maximal norm M, and denote its exponent by e∈{3,4,5}. Fix the other two factors up to units, with norms U≤V. Rearranging exponents gives

```
X ≥ M³ V⁴ U⁵ ≥ V⁷ U⁵ ≥ (UV)^6.
```

The number of Gaussian integers of norm ≤R is O(R). Thus each dyadic norm box contributes O(UV) fixed rows and the feasible row count is soft-O(X^(1/6)). For an explicit no-waste enumeration, if the first fixed norm is u of exponent i, loop only through u^(e+i)≤X. For the second norm v of exponent j, take the smaller bound from u^(e+i)v^j≤X and u^i v^(e+j)≤X. These are precisely the conditions that a real norm M≥max(u,v) could obey the product bound. Each first-factor iteration has a feasible row v=1, so the loops add no larger exponent. Coordinate loops in a disc and exact integer roots give a streaming implementation. Ties are harmless in a least-only search.

## 2. Recover all candidates in one row

Let K be the unit times the two fixed powers. Rotate a candidate free factor to z=p+iq with q>0 and |p|≤q. Enumerating the four total units keeps the equation invariant. Necessarily gcd(p,q)=1, since Im(K z^e)=1. Let Q=floor((X/N(K))^(1/(2e))). Check 1≤q<8 by direct enumeration.

For q≥8, let φ be the argument of z in [π/4,3π/4]. As |sin(arg K+eφ)|=1/(|K| |z|^e)≤1/q^e, some zero angle φ₀ is at distance at most π/(2e q^e). Along this short arc, |(cot)'|≤3. Then r=cot φ₀ is in [−2,2] and

```
|r−p/q| ≤ 3π/(2e q^e) < 2/q^e ≤ 1/(4q²).
```

Here r is a real root of P(s)=Im(K(s+i)^e), a nonzero polynomial of degree at most e. Every finite real root is simple; adjacent upper-half-plane zero angles differ by π/e, so adjacent finite roots differ by at least π/e, since |(cot)'|≥1. An exact sign grid of step 1/8 on [−2,2] finds every root, either at an endpoint or in one sign-changing cell. Bisect with dyadic rational arithmetic to obtain an approximant of error at most 1/(32Q²). Each wanted p/q is within 1/(2q²) of one approximant and is therefore a convergent of its signed floor continued fraction. Check these convergents in the original Gaussian equation and require positive t and both norm bounds. Bisection, convergents and checking a fixed number of roots cost polylogarithmically many bit operations. Keeping only the least witness uses polylogarithmic space; a listing interface could instead stream with duplicates.

## 3. General fixed fullness threshold

The argument also covers t²+1 being k-full for any fixed k≥3: use Gaussian factor exponents k,k+1,…,2k−1. For nonzero residues j modulo k an exponent of k+j suffices, and the residual exponents are multiples of k. Fix all but a factor of largest norm. For a sorted vector of log norms x₁≤⋯≤x_k, the smallest possible log product for that vector uses descending exponents. Express the sorted vector as a nonnegative sum of vectors that are one on a suffix and zero elsewhere. A suffix of length m≥2 contributes m k + m(m−1)/2 to the log lower bound and m−1 to the log count of fixed factors (the largest factor is free). Suffix length one contributes only to the lower bound. Consequently the general time exponent is

```
ρ_k = max over 2≤m≤k of (m−1)/(m k + m(m−1)/2).
```

This gives 1/6 for k=3 and is strictly below 1/k for every k≥3. Enumerate fixed factors one at a time under the necessary and sufficient norm relaxation obtained by setting remaining fixed norms to 1 and the free norm to the largest assigned norm, at least 1. This is monotone in each newly chosen norm. Each prefix can be filled with unit fixed factors in the relaxation, so at each level the number of prefixes is bounded by the number of complete rows. The same angular argument works with a fixed grid smaller than π/(2k−1), and equality at the cutoff is allowed. This extension is analytic; the exact runnable suite below is for k=3.

## Fixed positive square shifts

The same exponent ρ_k holds for the least positive t with t²+D²≤X and t²+D² k-full, for any fixed positive integer D. In this statement, constants may depend on both k and D. Outside the Gaussian primes above the rational primes dividing 2D, the two conjugate factors t±iD are coprime and no inert prime can divide t+iD. As above, rational valuations at these nonexceptional primes transfer unchanged to a single Gaussian prime. For each of the finitely many exceptional Gaussian primes, put its entire valuation into an offset K₀ if it is below k, or put no power into the offset if its valuation is at least k. There are only finitely many offsets to try, since the included valuations are each between zero and k−1. The remaining Gaussian product is made from the same k powers as before. Search with cutoff X/N(K₀), include the offset in K during row recovery, and check the rational valuations at primes dividing 2D directly on each resulting norm. Outside that fixed set, any reported norm is already k-full by construction.

The fixed-row equation is now Im(K z^e)=D. Its candidate p,q need not be coprime: if g=gcd(p,q), then g^e divides D. Enumerate this finite set of possible g and write z=g z₀, replacing the right-hand side by D/g^e and dividing the norm bound by g². The angular error is enlarged by at most D, so handle q<8D directly and use the same continued-fraction argument beyond that threshold. The resulting bit-operation and space exponents do not change. For D=1 the exception checks and gcd enumeration reduce to the original case.

## Replay and scope

Run `node gaussian_square_first.js`, optionally with explicit decimal cutoffs as arguments. The reference uses BigInt arithmetic only, verifies 153 planted positive fixed rows against 323,595 literal row comparisons, and compares five full cutoffs through 10^8 with direct factorization. It reports the least t, not a stored global witness list. No formal Lean proof, verified general cutoff extension, or unbounded result is claimed.

With the exact row pruning now used in the reference, discard a fixed product C if gcd(Re C, Im C)>1, since that divisor would also divide Im(ε C z^e)=1 for every z. The constant sign grid reuses exact powers of (j+8i), and the small-q scan reuses exact candidate powers. At X=10^30 the search found no witness: 2,020,768 unit rows rejected by the common divisor and 392,300 solved, totaling 2,413,068. This extends the checked square-first slice only, not the earlier general mixed cutoff in [PR #139](https://github.com/derekblair/math-proofs/pull/139). Replay with `node gaussian_square_first.js 1000000000000000000000000000000`.

The initial unpruned implementation also passed the complete 10^30 replay, independently solving all 2,413,068 rows. The pruned reference then extended the square-first cutoff to **10^36**, with zero hits in 25,050,796 rows (21,077,328 pruned and 3,973,468 solved). This remains specific to the perfect-square first endpoint. Replay with `node gaussian_square_first.js 1000000000000000000000000000000000000`.
