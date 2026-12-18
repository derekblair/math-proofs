# Exact CPC for detached endpoint extensions and interval padding

December 7, 2026. Uses the independently reviewed single-rank/gap likelihood-ratio theorem in [RankWindowLikelihoodRatio.md](RankWindowLikelihoodRatio.md) to give a larger exact class of the Brightwell–Felsner–Trotter cross-product inequality beyond deterministic or constant-window anchor ranks. The full arbitrary-poset CPC and 1/3–2/3 conjecture remain open. No priority claim.

For a poset P and three marked elements x,y,z, write F(k,l) for the number of linear extensions with positive gaps rank(y)−rank(x)=k and rank(z)−rank(y)=l. We prove the exact nonlocal inequality

    F(k',l)F(k,l') ≥ F(k,l)F(k',l')  for k<k', l<l',

in the classes below. This includes the adjacent CPC.

## 1. Positive-binomial kernels

For r≥0 define a_j=binom(j+r,r) for integers j≥0, with zero elsewhere. On its positive support, a_{j+1}/a_j=(j+r+1)/(j+1) is nonincreasing. So a is log-concave with contiguous support. The same holds if it is truncated to any contiguous range of j.

Thus the Toeplitz kernel K(k,i)=a_{i−k} is TP2: for k<k' and i<i', the products at the two middle arguments i−k and i'−k' dominate the products at the extremes i−k' and i'−k (equal sum, extreme spread no smaller). If the extreme product is positive, both middle arguments lie in the positive support; otherwise the determinant is automatic. This argument applies to any nonnegative log-concave sequence with interval support.

Conversely the anti-diagonal kernel H(i,l)=b_{q−i−l}, for another such positive-binomial sequence b, is reverse-TP2: for i<i',l<l', the direct arguments q−i−l and q−i'−l' are the extremes, and q−i−l', q−i'−l the middles. So H(i,l)H(i',l')≤H(i,l')H(i',l). These elementary facts include support zeros.

By the nonlocal single-marker likelihood-ratio theorem in RankWindowLikelihoodRatio.md, the rank-gap array C(i,l) counting ordinary extensions of Q with y at i and z−y=l is reverse-TP2 for all i<i', l<l', including zeros (transitivity and feasible y-rank support). Pointwise multiplication by the nonnegative reverse-TP2 H preserves reverse-TP2, since the two nonnegative inequalities can be multiplied.

Composition of a nonnegative TP2 matrix K with a nonnegative reverse-TP2 matrix C' is reverse-TP2, by the 2×2 Cauchy–Binet identity: each minor of the product is a sum of products of a nonnegative minor of K and a nonpositive minor of C'. This is the same criterion previously applied to unweighted sliding windows.

## 2. Detached predecessor and successor blocks

Start with an arbitrary finite poset Q (q labels), marks y,z∈Q, and an added first anchor x whose legal insertion slots into every extension of Q with y before z form the same integer interval [a,b] (the constant insertion-window hypothesis; it is enough that it holds on those relevant extensions).

Now attach an arbitrary poset R of r new labels below x, and an arbitrary poset S of s new labels above z. That is, include all relations R<x and z<S, preserving the original internal orders of R,S,Q and original x relations, and take transitive closure, with no other cross relations. All transitive constraints are respected automatically in the insertion procedure described below. In particular, no assumptions on widths of R,S,Q.

For each extension of Q with y at rank i and z at rank i+l, consider a full extension with x before y before z. All R labels are before x and all S labels after z. The gaps between the three marks therefore contain only Q labels. The desired gap k between x and y forces exactly i−k Q labels before x, so its insertion slot among Q is i−k+1, which must lie in [a,b].

There are e(R) ways to order the R labels, and binom(i−k+r,r) ways to interleave them with exactly those first i−k Q labels before x. The remaining Q segment between x and z has no new labels. After z, there are q−i−l Q labels and s labels of S, yielding e(S) binom(q−i−l+s,s) interleavings. These independent choices give a bijection with all counted extensions. Transitive constraints from R or S through their attachment marks hold because every R precedes x and every S follows z. Constraints on x relative Q are exactly its insertion window.

Consequently

    F(k,l) = e(R)e(S) sum_i K(k,i) C(i,l) H(i,l),

with

    K(k,i)=1[a−1≤i−k≤b−1] binom(i−k+r,r),
    H(i,l)=binom(q−i−l+s,s),

using zero outside nonnegative binomial arguments. Section 1 shows K TP2 and C·H reverse-TP2. The matrix product proves the nonlocal CPC.

### Disconnected endpoint component corollaries

- If x lies in a component disjoint from all other labels and is the greatest element (not merely a maximal element) of that component (possibly with arbitrary width below), remove that whole component and regard the remainder as Q. Its other labels form the detached predecessor poset R; the base x is isolated, [a,b]=[1,q+1]. This proves CPC for an endpoint anchor which has a variable original rank and an arbitrarily large independent predecessor component, not just an isolated x.
- Dually, if the LAST anchor z is the least element (not merely a minimal element) of an independent component, the same criterion applies.
- Both constructions can occur simultaneously, even with x,y,z in three disjoint components (the middle component arbitrary).
- If the base x has a nontrivial fixed insertion interval from an ordinal block decomposition, the detached R and S extensions still preserve CPC.

## 3. Closure under padding the two marked intervals

This is a separate closure statement that applies to ANY poset already known to satisfy nonlocal CPC on its given triple.

Insert a new poset U (u labels) constrained only by x<U<y and internal relations, and another V (v labels) constrained only by y<V<z and internal relations, taking transitive closure. All old counted extensions have x before y before z; insertion changes no old relative order. If the endpoints were previously incomparable, adding a nonempty U or V forces the relevant comparison, but that comparison already holds in every counted old word. In the new extension the gap k has u extra labels and l has v extra labels. Given an old word with gaps k−u,l−v, the open interval between x and y has k−u−1 old labels; merge any U extension into it in binom(k−1,u) ways. Similarly merge V into its own disjoint interval in binom(l−1,v) ways. Every transitive relation from the new labels to old labels follows from the endpoint constraints, so no extra interleaving restrictions are introduced.

Therefore

    F_new(k,l)=e(U)e(V) binom(k−1,u) binom(l−1,v) F_old(k−u,l−v),

with zeros outside positive old gaps. This is a common row/column shift and positive row/column scaling, preserving every reverse-TP2 minor. Thus one may pad both marked intervals by arbitrary detached internal posets without losing any CPC inequality. This gives a reduction for triples whose interval interiors contain autonomous detached blocks; arbitrary interleaving cross relations are not covered.

## 4. Exact checks

`node detachable-anchor-cpc-replay.cjs` checks:
- 940,896 integer TP2 minors of truncated positive-binomial Toeplitz kernels.
- 63,528 reverse-TP2 anti-diagonal binomial weight minors.
- 2,612 literal full-poset fixtures with arbitrary small Q, detached predecessor/successor blocks, and either isolated or constant-window x. All predicted formula counts agree with literal full enumeration.
- 103,996 adjacent CPC cross-products (3,438 strict), all pass.

The proof is elementary using the prior rank-window MLR result, not a numerical hypothesis. `node interval-padding-cpc-replay.cjs` independently checks 3,201 arbitrary base/padded posets, 111,795 literal count equalities (8,443 nonzero), and 50,588 adjacent minor-sign comparisons; all pass. DetachedAnchorCPC.lean kernel-checks the ratio arithmetic, pointwise reverse-TP2 product, row-column scaling and two-summand expansion (Lean 4.36.0, standard propext and Quot.sound only). The full pointwise MLR and the above infinite-class proofs are written rather than end-to-end Lean-verified; no unrestricted CPC claim.

Independent review at 82e24191 (Quagmire, Board replies _42 and _43): both count bijections and all determinant sign directions passed. Independent Python enumeration agreed in 1,500 detached fixtures (r,s≤2 with arbitrary internal orders, isolated base x) with 7,291 nonlocal CPC cross-products, and 1,500 padding fixtures. No failures. The explicit greatest/least and padding-order wording fixes are incorporated above. This review used the already-reviewed nonlocal RankWindowLikelihoodRatio dependency rather than re-proving it, and did not independently test nontrivial constant slots or formalize the infinite proof in Lean. See OrdinalSeparatorCPC.md for further exact CPC classes.
