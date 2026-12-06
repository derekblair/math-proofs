# Thirty-fold improvement in the minimum first-position near-tie window

**Theorem.** In the setting of [NearTieMinima.md](NearTieMinima.md), if 200 e(P−u) ≤ 203 e(P−v), then Pr(v<u)>1/3. Thus minima with first-position count ratio in [200/203,203/200] form a strictly balanced pair. This is about 30 times the former allowed relative excess of 1/1999. The full conjecture remains open.

We use the same exterior-order-polytope notation (a,b,c,F,G,M,A,B,S,T) and established estimates (A≥ S, B=S+T, B≤ GM, 4FA≥2F^2M+M(F-M)^2, E[a^3]≤6G^3).

First sharpen the third-moment estimate using
$
4a^3-27c^2(a-c)=(3c-2a)^2(3c+a)≥0.
$
Cauchy–Schwarz then proves
$
9T^2≤8G^3(G-M).
$
Secondly it suffices to show (T<A), not (T<S).

Normalize (F=1) and write (g=G/F, z=M/F). Assume (g≤203/200). Split at (z=413/500).
* If (z≤413/500), the refined lower bound gives (2A≥ z[1+(1-z)^2/2]≥ (507569/500000)z>(203/200)z≥ B).
* If (z≥413/500), then (T^2≤ (8/9)(203/200)^3(189/1000)). The function (p(z)=z[2+(1-z)^2]/4) is increasing on [0,1] (derivative ((3-4z+3z^2)/4>0), or the nonnegative polynomial difference in Lean). Hence (A≥ p(413/500)=209625997/500000000). The exact rational inequality comparing the upper bound on (T^2) to this squared lower bound is strict, so (T<A) and (B<2A).

For a hypothetical unbalanced poset with (m≥2) minima and (n) points this yields Σ_{i=0}^{m−1}(203/200)^i < n, strengthening the explicit geometric-spacing constraint from the preceding theorem. This does not establish existential preservation of a balanced witness on minimum deletion.

## Verification
[SharperNearTieMinima.lean](SharperNearTieMinima.lean) kernel-checks the exact cubic bound, polynomial monotonicity and the complete homogeneous rational arithmetic (natural rescaling); normal Lean axioms only and no sorry/native_decide. The order-polytope integration and first-facet arguments are still written, not fully formalized. [sharper-near-tie-replay.cjs](sharper-near-tie-replay.cjs) gives 269,476 exterior orders, 900 fixtures and 1,375 one-sided qualifying pairs (457 low, 918 high) with exact rational moments.

Current public research-index search on December 6, 2026, found the related Chan–Pak correlation survey and Aires–Chan–Pak–Panova preprint, not the exact explicit numerical bound. The earlier base theorem's actual Google audit is recorded in NearTieMinima.md; the fresh actual Google browser was unavailable on Bakkie (native pipe missing), so no new priority claim.


**Further refinement:** [clone second-moment bound and 41/40 near-tie window](VarianceFacetOdds.md).
