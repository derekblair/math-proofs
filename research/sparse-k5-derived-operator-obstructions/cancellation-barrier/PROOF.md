# Derived-operator rank barrier despite complete signed K5 cancellation

This is an explicit obstruction to a particular unrestricted algebraic strategy, not a K5 counting lower bound. It concerns the natural operator obtained after eliminating one role exactly but before contracting the two remaining internal pair weights. No repository edits or external priority claims.

## Operator and exact cancellation family

Fix any partition into ordered pairs AB and DE and apex C. Define on actual AB and DE axes
  B((a,b),(d,e))=
    w_AD(a,d)w_AE(a,e)w_BD(b,d)w_BE(b,e)
    · Σ_c u_C(c) w_AC(a,c)w_BC(b,c)w_CD(c,d)w_CE(c,e).
Then exact signed K5 is the scalar bilinear contraction of B with AB and DE factors and their two endpoint unaries each. Absorbing those factors into B instead multiplies rows/columns by nonzero diagonal weights in the family below, preserving rank. This is a fully derived transfer operator: apex summation and its cancellations are already performed exactly. It is not the uneliminated wedge matrix.

In five equal even-size n tagged domains indexed by 1,…,n, take all ten complete binary factors S(i,j)=1+[i=j], and all five unary factors +1 on first p=n/2 labels and −1 on last p. Every structural factor edge lies in a K5 and all weights are from a fixed bounded integer set. The scalar is identically zero: simultaneously swap each positive label with its paired negative label in every role. Equality-based edge weights stay fixed, while product of five signs changes sign. The involution has no fixed tuple. Thus the example has complete final signed cancellation, not a mere generic random full-rank argument.

## Rank in every paired orientation

Choose the same positive index universe in all four nonapex roles. Restrict each pair axis to one ordered representative of each unordered 2-subset of distinct positive labels, giving r=binom(p,2) rows and columns. Let W be their r×p incidence matrix and k=|X∩Y|∈{0,1,2} for a row pair X and column pair Y. Then cross product of four edge weights is 2^k. The signed apex sum equals 4+k exactly:
* All negative apex labels contribute −1, cancelling the positive baseline +1 for every index.
* Among positive labels, each of the four endpoint occurrences contributes +1 for its equality with the apex, and a shared index yields one additional +1 from the product of its two equalities. There are exactly k shared indices and no duplicate within either chosen pair.

Thus the exact submatrix is
    B' = 4 J + 6 W W^t + 8 I.
Indeed at k=0,1,2 the product 2^k(4+k) is 4,10,24; k=2 iff identical pair labels, and WW^t has entry k. Both J and WW^t are positive semidefinite over reals, so B' is positive definite with minimum eigenvalue at least 8. Rank r over Q, also over real ordered arithmetic. Same algebra holds for all 15 unordered choices of two disjoint pairs (30 if exchanging row/column counts separately), since the five role assignments are identical under role permutations. All ordered representatives chosen are actual nonzero AB and DE edges. With m=10n², r=Ω(m).

The raw apex-only transfer on the same submatrix is 4J+WW^t, rank exactly p for p≥3 because W has full column rank (x_i+x_j=0 for all pairs forces zero over Q), and J is in its column span. After multiplying the four inherited cross edges, rank grows to r. In particular even subtracting ALL constant and one-label aggregate terms 4J+6WW^t from B' leaves 8I, still rank r. On the codimension-at-most-p subspace orthogonal to incidence columns the eigenvalue is exactly 8. A rank-deficient approximation to B' cannot have spectral error <8 by applying the difference to a unit vector in that approximation's kernel.

## What this blocks, and what it does not

No universal sublinear exact rank cap on this derived operator follows from dense support, bounded weights or even cancellation of the entire final scalar. Invertible changes of basis on either pair axis preserve rank. If an exact approach covers it by sums of low-rank local blocks (any overlaps and cancellations, zero-pad each as an operator), total ranks of those blocks must be ≥r by subadditivity, independently of which orientation is used for this transfer. Allowing o(m) arbitrary exceptional entry corrections cannot make rank polylog, because each correction changes rank by at most one even after restriction; dropping o(m) rows/columns also leaves rank Ω(m). This argument does NOT bound algorithms that contract directly without representing B, change representation nonlinearly, exploit this example's explicit permutation, or admit a linear-size sparse residual (indeed B' itself explicitly has an identity addition). It is not a time lower bound. No general sparse exact K5 exponent is changed. Internal #277 rank promises and #260 general same-weight model are simply comparator context; [Williams–Zamir](https://arxiv.org/abs/2611.09764) dense/large k result is not a claim about rank of this operator.

Exact standard-library controls: sizes 4,6,8,10,12,14; 90 all-orientation rank audits each for apex-only and full operator, 12,180 literal derived entries checked against independent overlap formula and incidence form, 90 arbitrary two-entry perturbation rechecks, and exact literal signed sums zero over 141,568 tuples at n≤10. Proof is symbolic for every even n, not extrapolation from controls.
