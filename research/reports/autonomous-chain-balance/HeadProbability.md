# A head-probability bound for the width-three separator

**Theorem.** Let b be a minimal element of a finite poset. Let a,c be distinct from b and each other. In a uniform linear extension, if P(b<a), P(b<c) ≥ 1/2, then
`P(b<a and b<c) > 2877/10000`.
In particular if {a,b,c} is the set of minima, a weak head-to-head winner comes first with probability > 0.2877. This improves the 1/4 bound obtained by directly multiplying the two probabilities using Shepp. The conclusion is not 1/3 and the full balance conjecture remains open.

## Continuous reduction

Draw a point uniformly from Stanley's order polytope P in [0,1]^n. Almost surely its coordinate order is a uniform linear extension, because each extension chamber is a simplex of volume 1/n!. For b=t let f, h_a, h_c, h_ac be the density slices of the unrestricted polytope and of the intersections with x_a≥t, x_c≥t, and both inequalities, respectively. These are *unnormalized with respect to restriction*, so their integrals are 1,p_a,p_c,q. The four slices are log-concave by Prékopa (equivalently, the convex-section volume inequality from Brunn–Minkowski). At t=0 restriction does not cut the slice, and f(0)>0 because b is minimal. Moreover f is nonincreasing: as t increases, the lower bounds on coordinates above b only increase, while nobody is below b. Rescale t by f(0), and all densities by 1/f(0), so each starts at 1 and f≤1. Use the rescaled t throughout.

There are two different uses of positive association. At fixed t, the coordinate lattice order makes the feasible section a sublattice, so the uniform density is MTP2 (the min/max lattice inequality) and satisfies FKG. Thus h_ac/f≥(h_a/f)(h_c/f) at each positive slice. Separately the ratios h_i/f are nonincreasing in t. To see this in the original cube, shift every coordinate by −t and fix the shifted b at 0. Comparing t₁<t₂, use the common box [-t₂,1−t₁] with the same order constraints and b fixed. Its law is also FKG. The box at t₁ conditions that law on an increasing event (every coordinate ≥−t₁); the one at t₂ on a decreasing event (every coordinate ≤1−t₂). Consequently each increasing indicator 1[x_i−t≥0], now the same function in both boxes, has larger expectation at t₁. This argument does not require a and c themselves to be minimal. Continuous FKG here can also be obtained by discretizing each box, applying lattice FKG to its grid points and taking volume limits at interior t.

Write z=∫₀ᵗ f with inverse t(z) on 0<z<1. Since f≤1, t(z)≥z. Put g_i(z)=h_i(t(z))/f(t(z)); it is decreasing and bounded by 1. Then ∫₀¹ g_i=p_i, while q≥∫₀¹ g_a g_c.

## Two-sided bound around the median

If a log-concave slice h with h(0)=1 has mass p, its tail S(t)≤p exp(−t/p). Indeed S/h is nonincreasing by integrating the nonincreasing ratios h(t+u)/h(t) over u≥0, hence the hazard h/S≥1/p. This also handles compact support by extension by zero. In particular
`∫₀ᶻ g_i ≥ p_i(1−exp(−z/p_i)) ≥ (1−exp(−2z))/2`,
where the middle expression is increasing in p_i.

Set A_i=∫₀^{1/2}g_i and define z_i∈[0,1/2] by A_i=1/2−z_i exp(−2z_i). Existence and uniqueness follow from the preceding lower bound and A_i≤1/2; x exp(−2x) strictly increases up to 1/2. On [0,1/2], g_i dominates the clipped exponential G_i(z)=exp(−2 min(z,z_i)) in prefix integrals. Up to z_i this is the tail inequality; after z_i it is concavity of the cumulative integral of g_i above the chord joining its lower bound at z_i to the exact total at 1/2. Integrating against any nonnegative decreasing function preserves this prefix order (layer-cake over prefix intervals). Replacing the two factors one at a time therefore lower bounds the joint integral on [0,1/2] by ∫G_a G_c there. Exchange names so x=z_a≤z_c=y, put u=y exp(−2y), and integrate the three pieces 0..x..y..1/2. This gives (1+exp(−4x))/4 − exp(−2x)u.

On [1/2,1], Chebyshev's integral inequality gives ∫g_a g_c≥2(p_a−A_a)(p_c−A_c)≥2x exp(−2x)u. Meanwhile the *actual joint* mass in this half is ∫_{t(1/2)}^∞ h_ac ≤ q exp(−1/(2q)), using its own log-concavity and t(1/2)≥1/2. Thus
```
q ≥ (1+exp(−4x))/4 − (1−2x) exp(−2x) u,
2x exp(−2x)u ≤ q exp(−1/(2q)).
```
The joint-slice upper bound is essential; a lower bound from the two marginal profiles alone is weaker.

## Exact final inequality

Suppose q≤Q=2877/10000; put M=Q exp(−1/(2Q)), z₀=209/1000. The function q exp(−1/(2q)) increases. Always u≤1/(2e) and u≥x exp(−2x). For x≤z₀ substitute the upper bound 1/(2e) to obtain q≥F_A(x)≥F_A(z₀), where
`F_A(z)=(1+exp(−4z))/4−(1−2z)exp(−2z)/(2e)`.
It is decreasing on [0,1/2] since exp(2z)(1−z) increases there up to e/2. For x≥z₀ instead substitute u≤M/(2x exp(−2x)), yielding q≥F_B(x), where
`F_B(z)=(1+exp(−4z))/4−M(1/(2z)−1)`.
Feasibility gives 2x² exp(−4x)≤M. As z² exp(−4z) increases on [0,1/2], F_B′(z)=(M−2z² exp(−4z))/(2z²)≥0 on [z₀,x]. The strict rational/Taylor check eM<z₀ exp(−2z₀) implies F_B(z₀)>F_A(z₀). In both cases q≥F_A(z₀)>Q, contradiction. The Lean file checks the integer cross-products of the two rational comparisons, enclosing the exponential by its Taylor polynomials of degrees 12 and 13 (their signs bound exp(−v) by Taylor's theorem on v≥0). No floating-point assertion is used in the proof.

## Consequence for 1/3–2/3

In the width-three separator of [SeparatorFrontier.md](SeparatorFrontier.md), the hypothetical length t=3 and five strict margins imply the upper pivot b beats both rival heads in T, with 1/R its probability of being first and R³−R²−7R−6>0. The new theorem gives R<10000/2877. For R≤3 the prior joint lower-bound inequality already rules out t=3; for R≥3 put v=R−3. The cubic is v³+8v²+14v−9, increasing for v≥0. At v=1369/2877 it is negative by the last Lean certificate. Hence **t≤2 for any upper poset in the separator configuration**. This discharges the prior head-probability bottleneck. Interior pairs without a separating endpoint, and the remaining two-slot case, are not settled.

## Exact upper-bound family

Add k maximal vertices above a only, k above c only, N above {a,b}, and N above {b,c}. Integrate out these maximal coordinates. Within each order chamber of (a,b,c), substitute y=−log(1−x) on each minimal coordinate and integrate independent gaps between their sorted y values. Relative weights for b first, middle, last are
```
(k+2N+2)/(2k+2N+2),   1,   (k+N+1)/(2N+1).
```
For example the total rate of the first gap is 2k+2N+3 in every chamber, the other two rates are (2k+2N+2,k+N+1) in a b-first chamber, (k+2N+2,k+N+1) in a b-middle chamber, and (k+2N+2,2N+1) in a b-last chamber. The chamber multiplicity is two in each case. At the limit κ=k/N→(√5−1)/2 the outside weights agree, and the first-place fraction tends to (√5−1)/4≈0.309017. Approach the ratio from below, or take the largest integer k giving strict wins, so equality of the pairwise margins is not needed. Thus even for finite posets with exactly three minima the uniform lower bound cannot reach 1/3.

## Verification and attribution

An interactive Gemini 4 Neon XHigh research pass suggested the two-sided median approach. The proof here was independently reconstructed, including the shifted-box monotonicity, the clipped-profile prefix order, the final rational bounds, and the corrected exact upper-bound family. The replay checks 4,800 distinguished heads (2,273 qualifying), 12 exact height-two instances and 999 exact formula families; these are independent checks, not proofs of the theorem. Lean checks the three rational certificates without axioms; it does not formalize the integral/convexity argument or the separator reduction end to end.

Literature context: [Shepp, The XYZ conjecture and the FKG inequality](https://doi.org/10.1214/aop/1176993791), [Stanley, Two poset polytopes](https://doi.org/10.1007/BF02187680), and [Chan–Pak, Linear extensions of finite posets](https://doi.org/10.4171/EMSS/97). A public index was checked for related head and rank inequalities. No priority claim or claim of a full conjecture resolution.
