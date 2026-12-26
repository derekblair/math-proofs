# Exact sparse K5 audit and quadratic isolation inside weighted C10

For every loop-free undirected m-edge graph G with signed
O(log m)-bit integer weights, the scalar

    #C10_w(G) + 132 · #K5_w(G)

is computable in O(m^(2+ε)) for fixed ε>0, plus O(n) if
isolates must be read. Counts are simple, non-induced, with
product-of-edge weighting. This is a same-input reduction in
both directions with a quadratic additive cost, not a new
standalone K5 speedup or a subquadratic C10 algorithm.

## Exact K5 primary benchmark

[Mathialagan et al., arXiv:2307.15871, §3.1 and Example 3.4](https://arxiv.org/html/2307.15871)
explicitly transfer their detection recurrence to exact counts
at the same cost. Their then-certified 2.057 is not the current
numerical plug-in. Use the full all-field rectangular upper
curve W of [Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1):
for sorted x≥y≥z, W=x+y if z(x+y)≤xy, and otherwise
W=(xy+xz+yz)²/(4xyz).

The known closure groups the five roles as two actual ordered
edges and one singleton. Group compatibility is a triangle
product containing all ten original factors once. For degree
threshold Δ=m^a the all-high shape is (1,1,1−a). If a K5
contains low vertices, assign it to the first such vertex in
a fixed order; count a weighted K4 on the permitted neighbors
of that anchor. The dense K4 shape is (2,1,1) with W=25/8,
hence low cost ≤m Δ^(17/8+ε). The high curve on a≤1/2 is
2+(1−2a)²/(4(1−a)). The equality equation is
25a²−33a+10=0, with a=(33−√89)/50≈.471320;
the common exponent is 1+17(33−√89)/400≈2.001555801888.
Low increases, high decreases on this interval; beyond 1/2
the high term is 2 but low is already ≥33/16. Thus this is
the optimum of those two certified charges, not a first or
globally strongest-known claim. Degree profiles near uniform
.4713 already realize those axis charges, so just bucketing
asymmetric cases cannot close the remaining certified gap.

In the dense n-vertex model, standard grouping gives
W(2,2,1)=4, not 5ω/3, because 5 is not divisible by 3.
An implementation that materializes the arbitrary pair–pair
matrix pays n^4 entries; this is not a scalar lower bound.
[arXiv:2611.09764, §6](https://arxiv.org/html/2611.09764)
reports a prior AI-found improvement for **finding** K5
over ω(2,1,2), without giving a specific K5 exponent or
a weighted K5 implementation there. Its explicit weighted
result is for 9-role patterns. Its published partial-swap
uses a wedge wholly inside a grouped triple, which is not
available directly in the 2,2,1 grouping. A 3,1,1 grouping
starts at W(3,1,1)=49/12; merely reducing the largest axis
requires a rank saving δ>3/2−√2 to get <4, plus genuinely
sub-n^4 factor preparation. This does not rule out a
different adaptation, including the earlier reported result.

### A stronger measured quadratic regime

Put t(v)=|E(G[N(v)])|. The weighted sparse K4 version of
the same named closure has cost exponent
β4=1+5(11−√101)/8≈1.5938276, by balancing
1+(5/4)a against W(1,1−a,1−a). At Δ=√m the K5 high
part is quadratic, and the low work is bounded by

    O(m^(3/2+ε)+Σ_(v:d(v)≤√m) min(d(v)^(25/8+ε), t(v)^(β4+ε))).

Test all d(v)² candidate neighborhood edges to build the
local graphs; these sum to ≤m^(3/2). Fixed-anchor edge
weights fold into unary/factor weights. This is quadratic
whenever the indicated measured sum is, e.g. when all low
v have t(v)=O(d(v)^(15/8)), because (15/8)β4<3.
Counting in connected components independently can help
clustered controls, but neither promise is universal.

One cannot infer that a sampled common neighbor covers
every K4 core merely from large pair/triple codegrees or
similar degrees. Start with one K5 and attach a separate
B-clique to each original triple, each filler joined to
exactly its chosen three base vertices and no other base
vertices. Every vertex has degree Θ(B); every base edge
and triangle has Ω(B) common neighbors. Yet every one of
that base K5's five K4 cores has exactly one extension.
This is a counterexample to the proposed inference, not
a hard graph or a refutation of all neighborhood covering.

## Isolating the only quotient not evaluated here in quadratic time

Partition Möbius inversion on the ten cycle roles extracts
injectivity, using coefficient ∏_B (−1)^(|B|−1)(|B|−1)!.
Loops vanish; edge w used r times gives w^r. The K5 tour
0,1,2,3,4,2,0,4,1,3 yields a proper quotient. Exact
enumeration finds 22 K5 quotients, each five double blocks
(forced by the original degree four and ten distinct edges)
and hence coefficient −1. Their edge powers are all one.
All are the **same weighted K5** input scalar; each K5
has 5! labeled assignments and a ten-cycle has 20.
The contribution to the ordinary weighted C10 count is
therefore −22·5!/20=−132·#K5_w.

This identity complements rather than replaces
[Curticapean–Dell–Marx, STOC17 Lemma 3.8](https://arxiv.org/abs/1705.01595):
their interpolation can extract K5 from C10 with a constant
number of linear-edge oracle graphs even if a putative C10
algorithm were subquadratic. Our reduction stays on exactly
the same weighted host, but has quadratic additive cost.

The identity quotient is a tagged weighted C10 with cost
m^1.8: at threshold Δ=m^(1/5), either fix any high role
and scan O(m) edges per root, or if all roles are low
compute two aggregated complementary length-five paths
in mΔ^4. Shorter cycle kernels are no slower.

Use a block-cut tree for proper partitions. To obtain all
rooted values of a block, differentiate once with respect
to a vector of independent unary weights on its root role.
Reverse arithmetic traverses the exact scalar circuit with
O(1) extra sum/product operations per gate. Degree plans and
structural supports are fixed from topology; retain zeros
if necessary, so no weight-dependent branch is required.
Combine different attached blocks by multiplication
conditional on the articulation image, as homomorphisms
may reuse labels. Fold unary weights into an incident
edge factor. Single-edge blocks are linear.

Enumerating every proper loop-free quotient gives 51
nontrivial biconnected support types, after suppressing
degree-two interiors but keeping all arm lengths and equal-length arm
multiplicities (original edge powers are separate weights). The exact structural script asserts the
following dispatch for all patterns, and tracks K5
separately. Every role-specific sparse factor begins
with O(m) structural entries.

* **No branch vertices:** the block is a simple cycle,
  treated by the colored cycle primitive.
* **Two branch vertices:** the block consists of arbitrary
  internally disjoint arms between two hubs. Fix one
  hub image, compute every weighted path endpoint row
  by an O(m) layered dynamic program, and sum their
  pointwise product over the other hub. At most O(m)
  roots, so quadratic, whatever path lengths occur.
* **Three branch vertices:** all three kernel pairs exist,
  and at least one has a direct edge. Precompute each
  nontrivial path's endpoint table in O(m²) by O(m)
  layered dynamic programming per possible start. The
  resulting kernel has three pair factors and a fixed
  direct edge (possibly with additional path weights),
  so iterate the O(m) direct edges and at most O(m)
  choices of the third vertex. Time O(m²).
* **Four branch vertices, six direct pairs:** fold extra
  paths onto their direct edges, leaving weighted K4.
* **Four branch vertices, five direct pairs:** let c,d
  be the missing direct pair and a,b the other two
  roles. Precompute all path tables for c,d in O(m²):
  fix each first label and do O(m) layered scans.
  Write Q(c,d) for their product (Q≡1 if no path).
  Fold any extras on direct pairs. If one of a,b is
  low (degree≤√m), for each a–b edge enumerate c,d
  in the smaller hub's neighbor lists, check both
  opposite edges and Q. Cost m(√m)². Otherwise use
  group (a,c) ranging over actual edges, and singleton
  roles b,d. Group-to-b multiplies the required edges
  a–b,c–b and group weight. Group-to-d contains a–d
  and Q(c,d); third factor b–d. Dimensions ≤(m,√m,m)
  and W(1,1,1/2)=2, including dense factor prep.
* **Four branch vertices, four direct pairs with two
  disjoint replacements:** direct core is C4, with
  opposite pairs carrying precomputed path products
  (a missing path gives the constant factor 1).
  If each opposite side has a low vertex, anchor
  their actual common edge and try one neighbor per
  side, testing the remaining core edge. Otherwise
  one entire side is high: group an actual core edge,
  leaving a high singleton and an arbitrary singleton.
  Each opposite path product belongs to the group
  factor for that singleton. W(1,1,1/2)=2.
* **Four branch vertices, four direct pairs with two
  adjacent replacements:** direct core is a triangle
  with an edge from its universal vertex a to fourth
  vertex d. Precompute the two path products between d
  and other triangle roles b,c (missing means 1). If a is low enumerate
  its three neighbors and test b–c: Σ_low d(v)^3≤m².
  If high group actual b–c, leaving a,d singletons.
  Both path products fold into group-to-d, edges a–b
  and a–c into group-to-a; third factor a–d. Same
  quadratic W charge.
* **Five branch vertices:** only K5 and a wheel W5
  (a four-cycle around a universal hub) occur, with
  no suppressed paths. For W5 fix the hub and count a
  tagged weighted C4 on neighbors (fold its four edge
  weights). Low hubs use dense O(d(v)^(9/4+ε)),
  summing to m^(13/8+ε); high hubs number ≤√m
  and each sparse tagged C4 costs m^1.5 via elementary
  high/low split. Total ≤m^(2+ε).

There are no unhandled branch cases. All plan choices remain
correct over field arithmetic or fixed prime powers with
invertible rational coefficients. For fixed ε and fixed
role count, finite rational bilinear schemes suffice for
outward-rounded dimension shapes; choose a constant prime
not dividing any denominators and use a power exceeding
twice the polynomial-magnitude answer bound. Recover the
integer numerator and divide outside modular arithmetic
by the constant automorphism factor. This gives deterministic
signed word-RAM bounds, not practical optimized code or a
Lean formalization.
