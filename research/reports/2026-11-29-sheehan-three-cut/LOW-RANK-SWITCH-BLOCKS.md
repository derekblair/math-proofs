# Search arbitrary switch lengths by interaction rank

Given the [binary switch matrix](GROUPED-SWITCH-DETERMINANT.md), write A=D+B, with D the internal switch blocks and B their off-block interactions, of rank r. For a specified family, **existence and minimum binary-encoded additive cost take deterministic 2^{O(r)} poly(input) time**, even for switches of arbitrary length. Exact integer counting takes 2^{r(r+1)/2} poly(input) time. A randomized hybrid charges only interactions involving long switches and leaves arbitrary short-short interactions intact. Choosing a family remains outside all these bounds.

## Border, eliminate, and compress a selection

Choose independent columns T of the symmetric B. With U=B[:,T] and C=B[T,T], the matrix C is nonsingular and B=U C^{-1} Uᵀ. In fact every column outside T is a combination of the columns in T; if C had a null vector, symmetry and those column combinations would extend it to a dependence of the chosen full columns. All spaces are over F₂, including the empty r=0 case.

Within each D_i, a congruence separates an invertible part E_i and a zero part. Apply the same row transform to U_i, giving V_i and W_i. Put Q_i=V_iᵀ E_i^{-1}V_i. For selected blocks S, border D_S by U_S with C as the added diagonal block. Eliminating C gives A[S], while eliminating the invertible E_i gives
```
[ C + sum Q_i    W_Sᵀ ]
[ W_S               0 ]
```
with W_S the stacked W_i. These operations preserve nonsingularity. Dependent rows of W_S make the border singular and cannot be repaired by more blocks. Otherwise let K=ker W_S, let H=C+sum Q_i, and restrict its bilinear form to K. The border is nonsingular exactly when H|K is nonsingular: from the kernel equations x∈K and Hx∈row(W_S), and the independent rows determine the auxiliary vector uniquely once x is known.

For exact counting store the pair W=row(W_S), H|K, using canonical bases, plus a nonempty flag. Inclusion appends independent null rows, shrinking K to K', and adds Q_i restricted to K'. Exclusion changes nothing. Mandatory and forbidden blocks remove a transition. Sum integer counts at collisions. For d=dim W the number of subspaces is at most a constant times 2^{d(r−d)} (the Gaussian binomial coefficient), and each restricted form has 2^{(r−d)(r−d+1)/2} possibilities. The product exponent equals r(r+1)/2−d(d+1)/2. Sum over d, accounting for the flag, to obtain the stated bound. Costs can also be carried per state if exact counts are needed.

## A representative basis gives single-exponential optimization

Use the 2r-dimensional ambient vector space on pairs (x,y), and represent each valid partial choice by the r-dimensional subspace
```
L = { (x,y) : x∈K, y−Hx∈W }.
```
Let p(L) be its exterior blade in degree r. It is well defined over F₂ since the determinant of every basis change is one.

Adding Q_i shears (x,y) to (x,y+Q_i x), inducing a linear transformation on exterior blades. Adding one null row w restricts x to w·x=0 and adds the vertical vector (0,w). The induced action on a blade is wedge with (0,w) after contraction by the linear functional (x,y)↦w·x. If w is independent modulo the existing W, the contraction gives a basis blade of the hyperplane intersection and the new wedge is nonzero, as required. If w is dependent, the contraction is zero, matching the invalid update. Apply this action for each row of W_i. Thus include and exclude are fixed linear maps on a space of dimension binom(2r,r). The terminal condition H|K nonsingular is equivalent to L meeting the horizontal subspace {y=0} only at zero, tested by the coefficient of the full vertical basis wedge. This is a linear functional.

Process candidate prefix blades by increasing accumulated cost and keep an independent basis in each nonempty-flag class. Every discarded blade lies in the span of kept blades of no greater cost. A fixed continuation acts linearly; if the discarded blade gives a nonzero terminal test, one of those cheaper or equal basis members gives a nonzero terminal test for the same continuation. Thus pruning preserves a minimum and an actual witness. With at most binom(2r,r) representatives per flag, the algorithm costs 2^{O(r)} poly(input) and supports arbitrary signed binary weights. It does not recover exact counts by this pruning, which deliberately discards multiplicities.

## Keep all short-short interactions

In the hybrid let D retain the entire short sector matrix (the square and six-switch coordinates) and the internal blocks of longer switches, so B charges only off-block interactions incident to a long switch. Apply the DP or representative reduction only on longer choices. For any selected short coordinates X, keep its full A_X and border it by U_X and the current long state. After eliminating the independent W rows, the residual test matrix is
```
[ A_X       U_X P ]
[ Pᵀ U_Xᵀ   Pᵀ H P ]
```
where columns of P are a basis of K. This elimination follows by splitting the r-space into K plus a complement dual to W: the complement and its null-row variables form an invertible block [*,I; I,0], whose inverse has zero complement-complement block, so does not change the displayed entries.

For a fixed X the test is a linear functional of p(L), even before actually computing which short subset to choose. If a nonzero z has A_X z=0 and U_Xᵀ z=0, the matrix is singular for every L. Otherwise [A_X,U_X] has full row rank; the pairs (z,x) with A_X z+U_X x=0 form an r-dimensional space, mapped injectively to the r-space S_X of pairs (x,U_Xᵀ z). The hybrid border is nonsingular iff L∩S_X=0 by the kernel equations. Thus the test is the top-degree coefficient of p(L)∧p(S_X). This proves a long representative basis suffices for every possible short selection simultaneously, including their costs. For each survived long representative, use the [grouped determinant](GROUPED-SWITCH-DETERMINANT.md) on its short blocks, treating the K border as mandatory. Exclude the planted choice when both selections are empty. The hybrid yields randomized 2^{O(r)} poly(input) search and minimum cost for binary long weights with short weights of polynomially bounded nonnegative sum. It does not promise general exact hybrid counts or arbitrary binary-weight short optimization.

## Replays and scope

`node replay-low-rank-switch-blocks.cjs` compares 33,980 literal principal-rank tests and 33,980 hybrid tests with borders, and repeats both with restriction to K. It checks 500 exact count and signed binary-weight optimum instances, 500 representative optima, and 3,994 representative comparisons against exhaustive long choices for individual short selections. 2,942 candidate blades are pruned in the representative passes. This is matrix-level replay; graph encoding is checked separately in the grouped-switch report. Related work includes [determinantal sieving](https://arxiv.org/abs/2304.02091) and [FPT algorithms over linear delta-matroids](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.89). No priority or Lean claim. Arbitrary interaction rank remains compatible with the [budgeted eight-switch hardness](EIGHT-SWITCH-BUDGET-HARDNESS.md); unrestricted Sheehan remains open.
