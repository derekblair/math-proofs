# A mixed-C4 dense row-projection frontier and two control families

No new unrestricted C4 upper bound or general lower bound is asserted.
This addresses only separate ordinary, explicitly dense rectangular
products for disjoint row groups, charged by the same proved curve as
PR #254. Sharing across groups, factor-aware or sparse arithmetic,
and splitting by middle vertices are not covered.

## Parameters and the cyclic counter-control

Write a=(7−√19)/6, β=1−a, n=1−a/2. Let B grow, A=B², and
take h a multiple of B with h=Θ(B^(2/a−2)). Thus A=m^(a+o(1)),
B=m^(a/2+o(1)), h=m^(β+o(1)), N=hB=m^(n+o(1)) for m=Θ(hB²).
H1,H2 have h vertices each; L1,L2 have N each. All edges lie along
the cycle L1,H1,H2,L2. For weighted edges the mixed scalar is
Σ_(i,z) (A_L1,H1 A_H1,H2)[i,z](A_L1,L2 A_L2,H2)[i,z].
The mask refers to structural reachability through L2, not cancellation.
A single marked entry can be isolated by keeping only the two weak
edges on one witness path.

The earlier cyclic example used low vertices (i,j), i∈Z_h,j∈[B].
Neighbors of (i,j) in H1 are i+floor(ht/B); neighbors in L2 are
(i+Bt,j); and (i',j) in L2 has H2 neighbors i'+k, 0≤t,k<B.
H1–H2 edges are cyclic forward differences in [0,A). Each per-row
mark set is exactly the A consecutive columns beginning at i. Every
strong row is structurally full: successive cyclic gaps among its
B high neighbors are ≤ceil(h/B)≤A. Therefore global outer projection
does not help, but groups of A consecutive residues (with all B
duplicates) have ≤2A wanted columns and ≤BA rows. Padding inner
dimension to h gives total certified exponent
β−a + W(3a/2,β,a) = 1.38279809755... on this mixed scalar, below
the original 1+a. This is a useful counter-control against treating
the cyclic witness as a universal row-grouping obstruction. All
marks can be formed explicitly in O(NB²) operations; the same count
suffices to read the computed coordinates and sum weak products.

## Expanding replacement family

Use the same four parts and fixed H1–H2 cyclic bands. Partition H2 into
h/B groups of B consecutive columns. Partition L2 into h/B groups of
B² vertices; connect each L2 group completely to its partnered H2
group. Independently for each row of L1 sample B iid uniform H1
vertices and B iid uniform L2 vertices; keep one edge per distinct
vertex. This is a simple graph. Fixed edges already number 2hB²,
and random edges number at most 2hB², so m=Θ(hB²).
L1 degrees are ≤2B. Every L2 random degree before dedup is stochastically
bounded by a binomial of mean B, and every H1 extra degree by a binomial
of mean B². Standard Chernoff plus union bound makes the max degrees
of L2 O(B) and H1 O(A); H2 already has degree 2A.
Each H1 has initially degree A, so the intended level scales are met.

Expansion lemma: with probability 1−o(1), every r-row subset has at
least Ω(min(U,rB/log m)) distinct labels among its draws, where the
label universe U is h for H1 draws and h/B for L2-group labels.
Indeed for t=floor(min(U/2,rB/(C log m)))≥1, the probability of
a violation at r is at most binom(N,r)binom(U,t)(t/U)^(rB)
≤exp((r+t)log m−rB log 2) ≤exp(−0.4rB) for sufficiently large B
and constant C≥10. (If the event states fewer than t rather than
at most t, extend its observed label set to a t-set.) Sum over every
r≥1, apply separately to the two uniform label processes and use
the union bound. Dedup of a draw does not affect its label union.
Each H2 label corresponds to exactly B wanted columns.

Also, with probability 1−o(1), each strong row is full: for fixed row
and H2 column, an iid H1 draw hits an eligible predecessor with
probability A/h, so failure ≤exp(−BA/h). Since h=o(B³) polynomially,
a union bound over Nh pairs applies. Conversely for each row and
each H1 middle index, its A H2-neighbor interval contains at least
A/B−1 whole H2 groups; its B weak-label draws hit one except
with probability exp(−Ω(BA/h)). A second union bound over Nh pairs
therefore guarantees that each retained first-factor edge has a
compatible marked output. Deleting middle indices with no such
output cannot shrink the projected inner sets. These high-probability
events hold simultaneously; the resulting expanding family exists
for every sufficiently large B and need not be exposed as a recipe
for a hard instance of arbitrary algorithms.

## Exactly what the ordinary dense template cannot certify

Assume a row partition into independent dense calls in full local
shapes, one per group: process that group's strong left and right
factors with all its rows, incident relevant inner indices, and
wanted output columns retained. Optionally use a common linear
column sketch for the rows of each group, fixed from structure and not
chosen from the edge weights, provided each marked scalar
is decoded from only the corresponding sketched row and known weak
data (no access to unsketched strong factors or other rows).
Fix the strong left factor to ones. The strong row can attain every
vector over the field by varying the right edge weights independently:
for each output column choose one compatible H1 and set that one
edge to the desired coordinate, with all others in that column zero.
For any coordinate marked on that row the weak factors isolate it.
Thus if a common linear column sketch is used, the coordinate
covector must lie in its row space; otherwise some vector in the
kernel changes the correct isolated scalar. This necessity allows
arbitrary nonlinear row decoders. It forces sketch rank at least
the group's union of marked columns. This rank statement does not
require charging any preprocessing of the linear sketch; the dense
template still explicitly pads the inner axis to its retained indices.

For r=m^x rows the required exponents, up to o(1), are
(x, min(β,x+a/2), min(β,x+a)). Let W be the established ordinary
rectangular upper-bound curve: for x'≥y'≥z',
W=x'+y' when z'(x'+y')≤x'y', otherwise
W=(x'y'+x'z'+y'z')²/(4x'y'z').
See [Amanov–van den Berg–Zuiddam, Corollary 4.17](https://arxiv.org/html/2610.30054v1);
the standard arithmetic cost of reading a dense matrix is already
at least the sum of its two dimension exponents.

When 0≤x≤β−a, the sum of the two largest exponents gives
n−x+W ≥ n−x+(x+a/2)+(x+a)=1+a+x.
When β−a≤x≤β−a/2, the sum of β and x+a/2 gives
n−x+W≥1+β>1+a.
When β−a/2≤x≤n, the latter two dimensions are both β.
The function W(x,β,β) is 1-Lipschitz in x: on the flat branch
this follows from the sum of the two largest coordinates, and on
the curved branch the derivative (β+β)²/(4β²)−β²/(4x²)
is at most 1 and nonnegative. Thus n−x+W(x,β,β)≥W(n,β,β)
=1+a. These cover all x; o(1) losses from logarithms are harmless by
continuity on the compact set of these exponent triples.
Consequently every charged group has cost ≥r·m^(1+a−n−o(1)),
and a disjoint partition sums to ≥m^(1+a−o(1)) because Σr=N.
No assumption of uniform group sizes is needed. Dense input/output
size alone proves the two small regimes, but only the specified
certified W charge (not a general arithmetic lower bound) proves the
large regime. The proof is also not a hardness claim about randomized
schemes which may use different primitives or additional strong-factor
data. Literature searches found the selected-entry thin algorithm
[Majdoddin, Theorem A](https://arxiv.org/html/2610.17420), whose
D≤N^.17227 premise does not cover the final regime's inner dimension,
and [Graia, Theorem 1.1](https://arxiv.org/abs/2608.18496) requires
actual product support, not a query mask; neither is ruled out in
some hybrid using sparse factors.

## Reproduction

Run python3 verify.py. Independent elementary controls verify both
cyclic reachabilities, exact mask union minima on enumerably small
sizes, weak weight isolation and strong independent coordinates,
and rational checks for the three dense-curve regimes. The
asymptotic expansion proof is analytical rather than inferred from
random experiments.
