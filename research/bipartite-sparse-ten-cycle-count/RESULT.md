# Exact sparse C10 on bipartite graphs; the clique frontier for unrestricted even cycles

**Positive result.** For every ε>0, the scalar count of simple
non-induced ten-cycles in a bipartite undirected graph on m edges
can be computed exactly in O(m^(465/256+ε)) =
O(m^(1.81640625+ε)), plus O(n) if isolated vertices must be read.
Signed O(log m)-bit integer edge weights are allowed; sum their
products on the counted cycles. No assumption on output size or
degrees. This proof does not give the bound for unrestricted graphs.

**Model and comparison.** [ICALP 2025, Lemma 6.1 and equations
(2)–(3)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.124/LIPIcs.ICALP.2025.124.html)
already gives 1.8 for a **weighted colored** 10-cycle, via the
combinatorial term. The square-based formula at ω=9/4 would
give 221/121, which is not the best term. Colored exact count
is not the same as counting arbitrary simple uncolored cycles.
The result here is a new explicit bounded-sparsity upper proof
for the simple bipartite scalar; we make no priority claim that
all previous algorithms in that exact model are slower. E.g.,
[Nakos–Ngo–Panayi, Nov. 2026](https://arxiv.org/abs/2605.30564)
has uncolored **listing** with exponent 23/13 at length 10
plus output size, a different regime. General cycle length
counting algorithms parameterized by the induced connected
subgraphs visited are also different, e.g.
[Giscard, Kriege, Wilson, arXiv:1612.05531](https://arxiv.org/abs/1612.05531).

## Unrestricted cycle counting inherits clique counting

An unrestricted exact simple C10 scalar is already 5-clique
**counting** hard under an edge-preserving constant-call Turing
reduction. This is an exact reduction, not a conjectural or
unconditional exponent lower bound. It is independent of
whether the input allows signed weights: all oracle graphs can
be unweighted.

The cycle partitions give its injective count as a linear
combination of unweighted homomorphism counts. Parallel
quotient edges are collapsed for such counts; loops vanish.
For π a partition of the ten roles, its coefficient is
∏_(B∈π)(−1)^(|B|−1)(|B|−1)! by partition Möbius inversion.
Every partition with r blocks has the same sign (−1)^(10−r).
An Euler tour of K5 gives a partition whose quotient is K5;
e.g. the circular labels 0,1,2,3,4,2,0,4,1,3.
Thus the total K5 coefficient cannot cancel; the bundled
integer enumeration gives exactly −22 in the injective count.
The constant factor between this and the ordinary count is 20.

The [Curticapean–Dell–Marx STOC 2017, Lemma 3.8](https://arxiv.org/pdf/1705.01595) complexity-monotonicity
reduction only queries the desired combination on categorical
products G×X of G with fixed-size graphs X. To see the
edge-scale consequence directly, let S be all simple graph
types on at most ten vertices. For every F∈S,
hom(F,G×X)=hom(F,G)hom(F,X). The square finite hom matrix
on S is invertible: factor hom by image graph into
surjective vertex-and-edge maps to the image and injective
maps from it, adjusting by automorphisms. Under order by
vertex count then edge count, these are lower and upper
triangular respectively with positive diagonals. Thus all
coefficients times hom(F,G) can be recovered by a fixed
rational inverse from constant many scalar calls. G×X
has at most 2|E(X)|m edges, preserving the edge exponent.
Recover hom(K5,G) and divide by 5!. In particular this is
not merely an obstacle to one trace formula.

For every fixed even length L≥10, extend the K5 tour by
backtracks of length two, giving the same hardness.
More generally, the first even L for which K_r, r≥3,
appears in the spasm is exactly

    L_even(r) = binom(r,2) + r/2,      r even;
                binom(r,2),            r ≡1 (mod 4);
                binom(r,2) + 3,        r ≡3 (mod 4).

For even r every vertex initially has odd degree, so at least
r/2 extra edge instances are needed; duplicating a perfect
matching suffices and binom(r,2)+r/2=r²/2 is even.
For odd r the original graph is Eulerian. In the odd-length
case r≡3 mod 4 the extra multiset must itself be Eulerian
of odd size; two-edge backtracks cannot change parity, and
the smallest positive odd option is a triangle. All larger
even lengths follow by backtracks. The same-sign argument
gives edge-preserving exact clique-hardness for all such r,L.
This avoids treating superseded large-k clique conjectures
as facts: see [arXiv:2611.09764](https://arxiv.org/abs/2611.09764)
for a recent large-k weighted clique algorithm.

## Why the bipartite model is different

In an undirected bipartite graph with sides X,Y, each mapped
walk of the ten labeled roles alternates. Evaluate separately
the two starting-side assignments. Injectivity then requires
only the five roles on X to be distinct from one another
and the five roles on Y to be distinct from one another.
Thus per starting assignment there are Bell(5)^2=2704
partition terms, with no loop terms. Use the same product
of Möbius coefficients on each side. An edge of multiplicity
r has weight w^r; the two injective totals sum to twenty
times the cycle count. The identity partition is a weighted
colored ten-cycle on fixed disjoint role copies. It costs
m^1.8 by fixing a high-degree role at Δ=m^1/5 and doing
linear-time layered dynamic programming, or, if all roles
are low, materialize the two aggregated five-edge path
tables in O(mΔ^4) and pair them. Apply these alternatives
separately to degree profiles (or disjoint high-role choices).
No randomized color coding is involved.

In other quotient terms, use the block-cut tree. Bridges
take linear time with unary factors. To obtain all rooted
values of a biconnected block, put an independent weight
variable on every possible image of its root role and
differentiate its scalar with respect to that vector.
Scalar counts are linear in this vector. Topology-only
selection of sparse supports and degree plans gives an
arithmetic circuit; retain structural zeros if necessary.
Reverse differentiation costs O(1) per addition or
multiplication gate via the product rule, and all factors
can be evaluated at fixed signs after differentiation.
Conditional on a host label for an articulation, different
blocks contribute independently because the quantities here
are homomorphism sums, not injective sums. Fold child
unary factors into an edge incident with the respective
role; conduct the same process bottom-up.

The bundled exact partition inventory finds these 12 nontrivial
proper biconnected supports (alongside single-edge bridges):

* C4, C6, C8.
* Theta with arm lengths (1,3,5), (1,3,3), (1,3,3,3),
  (2,2,4), or (2,2,2,4).
* K2,3 and K2,4.
* The three-branch kernel with 0–1 lengths 1 and 3, 0–2
  length 1, and 1–2 two length-2 arms.
* K3,3 minus one edge, equivalently the K4 kernel with
  two disjoint edges subdivided once.

Each length identifies a path with disjoint internal roles;
multiedge powers of the original quotient are carried in the
weights, not in these support labels. The verifier explicitly
walks each degree-two chain between branch vertices from both
ends and canonically records its length and multiplicity.
The 2704 quotient assignments consist of all pairs of
restricted-growth strings independently on the two parity
sides. This covers every possible term; no assertion about
non-bipartite quotient supports is being made.

## Previously available block primitives used here

All rectangular exponents use the symmetric all-field curve W
of [Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1).
For axes x≥y≥z, W=x+y if z(x+y)≤xy, otherwise
W=(xy+xz+yz)^2/(4xyz). It is coordinatewise nondecreasing:
in the curved branch differentiate using x>yz/(y+z) and its
two permutations; continuity handles thresholds and zero axes.
It includes dense input/output reading costs.

Auxiliary colored C4, C6, C8 exponents are respectively
5900/4096, 6578/4096, 7040/4096, checked by exact degree
intervals in the supplied independent source. Briefly, a
path table starts at edge cost 1. Append/prepend charges
the previous path construction exponent plus the appended
internal role degree; a split charges the max of the two
shorter path bounds and W for the outer endpoints and split
role. Close by pairing complementary path tables or fixing
each vertex of one role at cost m per root. This is the
[Yuster–Zwick profile recurrence analyzed in arXiv:1904.03741,
equation (4)](https://arxiv.org/pdf/1904.03741), with W instead
of their explicitly square-tiling estimate. Every real profile
is covered by closed integer-scaled boxes; high endpoints
bound degrees in path extension, low endpoints bound sizes
for MM. Integer ceilings bound the curved expression.

For theta with a length-one arm, compute the other desired
path entries only on its edge support: make independent
closing-edge variables, evaluate its corresponding colored
cycle scalar and differentiate once. Arm length up to five
uses at most the colored C6 bound. Then multiply the required
path entries on each closing edge, multiply its actual arm
weight and sum. No unintended collisions need be edited:
we are evaluating a quotient homomorphism pattern.

For K2,t, t=3,4 on its tagged roles, hub exponents a≤b and
minimum leaf exponent s, five plans cost
2−b; 1+(t−1)b; 1+s+a; W(1−a,1−s,1−b); and
max(1+(t−1)a,1+(ceil(t/2)−1)b,
W(floor(t/2)(1−s),1−b,ceil(t/2)(1−s))).
They are respectively a fixed hub, two full star dictionaries,
minimum-leaf pair mask plus sparse path scans, all leaf path
MM, and the paired-leaf high-hub star multiplication.
All cover the same exact scalar: in the last plan materialize
the smaller hub's star sums by the full ordered leaf key,
while the larger hub's star sums are a product grouping the
first and second halves of that ordered key. Independent exact
three-dimensional verifiers give 6652/4096 for t=3 and
6963/4096 for t=4. The three-branch quotient above reduces
to K2,3: fold the extra length-three 0–1 path into direct
edge 0–1 by colored C4 differentiation. The two 1–2
length-two paths and the path through 0 are its three arms.

## A K3,3−e primitive that stays below 465/256

Call the core roles a1,a2 on one side, b1,b2 on the other,
all four cross edges present in the pattern. The degree-two
roles supply two weighted length-two tables Q_A(a1,a2),
Q_B(b1,b2). Their exponents p,q are their role degree exponents.
Define a≤b as the smaller/larger of the minimum core exponents
on each side (swap the sides if necessary), and write a1,b1
for a minimizing role on its side. Pessimistically bound
each core role size by the size of its side's minimal-degree
role. Therefore Q_A can be materialized in time exponent
X=min(1+p,W(1−a,1−a,1−p)), and Q_B correspondingly by Y.
Or use a local lookup on demand by scanning the smaller
neighbor list at exponent a or b, respectively, ignoring
topological zeros. Call the chosen lookup exponent x_a or
x_b, equal to 0 when precomputed. Count the four core
edges times both path tables, using the best of these options:

1. Fix a highest-minimum (b) core role. Its two original
   edges to the core become unary weights. The adjacent
   pendant-to-other-core path can be summed as a unary of
   that surviving core role in O(m); the remaining pattern
   is a colored C4. Charge 1−b+C4.
2. Fix either degree-two role. The remaining graph is K2,3
   with unary weights, costing 1−max(p,q)+K2,3.
3. Enumerate one core wedge on either side of every
   a1–b1 edge, testing the closing edge, then multiply both
   wanted path values. Charge 1+a+b+max(x_a,x_b), plus
   both selected precomputations.
4. Group each actual a1–b1 edge as a vertex for a dense
   triangle closure, with singletons a2,b2. The pair axis
   has exponent min(1,2−a−b). The group-to-a2 factor is
   nonzero only if b1–a2 is an input edge; then include
   Q_A(a1,a2), b1–a2 weight and the group's a1–b1 weight
   (the latter at this factor only). Enumerating just these
   entries takes exponent 1+b+x_a. The group-to-b2 factor
   similarly filters on a1–b2, multiplying Q_B and that
   edge in exponent 1+a+x_b. The remaining factor is a2–b2.
   Dense initialization, matrix multiplication and final
   pairing are covered by W(min(1,2−a−b),1−a,1−b).
   This is not a full materialization of all potential
   weighted K4 edges.

The integer interval verifier tries each of the four Q-table
choices and both core evaluations. It confirms the target
465/256 over the entire real four-dimensional degree domain.

## The remaining two thetas, (2,...,2,4)

Let r=2 or 3 denote the number of short arms. The smaller/larger
hub degree exponents are a≤b, the minimum short middle degree
exponent is s, and x,y,z are the three consecutive long interior
roles from hub a to hub b. Denote by P(w0,...,wk) the computed
path recurrence cost for the indicated degree sequence.
Let M=min(1+y,W(1−x,1−y,1−z)) bound the middle length-2
table between x,z. The algorithm compares the following:

* Fix larger hub: compute r short rows and one long row,
  all in O(m) per root, then pair pointwise on opposite
  hub. Exponent 2−b.
* Fix any long interior: the two remaining path
  fragments yield independent unary weights on the hubs
  in O(m); remaining r short arms cost K2,r (C4 if r=2).
  Charge 1−max(x,y,z)+K2,r. For r=2 additionally fixing
  the chosen minimum short leaf leaves colored C6 with
  unary weights and exponent 1−s+C6.
* Materialize the wanted hub-pair table via the short
  middle of exponent s. At an entry, all other short
  arms take O(m^a) each. For the long arm use the
  precomputed middle M and two hub scans costing m^(a+b),
  or use the last length-three table and scan first
  neighbors at m^a, or use the first length-three table
  and scan last neighbors at m^b. The respective charges
  are max(M,1+s+a+b), max(P(x,y,z,b),1+s+a), and
  max(P(a,x,y,z),1+s+b). This is a topology-wanted mask;
  values can be signed and actual zeros cause no error.
* Materialize the full long table. The full short
  tables have the uniform cap
  max(2−(1−a)(1−b)/(2−a−b),2−a−b):
  below leaf degree threshold 1−(1−a)(1−b)/(2−a−b)
  enumerate wedges, above it MM is flat. If the
  denominator is zero the cap 2 also suffices.
  Charge the max of this and P(a,x,y,z,b).
* Lift the ordered tuple of all r short leaves to
  a single role T. For each hub enumerate its stars
  with those r leaves **and** its nearer long vertex,
  aggregate by (T,near). The two edge table exponents
  are A=1+ra and B=1+rb, and |T|≤m^τ, τ=r(1−s).
  The exact scalar is now the four-cycle
  T–x–y–z–T: the two lifted relations have eliminated
  separate hub summations and do not enforce equality
  between distinct leaf roles. Use any of these closure
  charges (all include A,B implicitly or explicitly):

      max(A,B,M,W(1−x,τ,1−z))
      max(A,B,min(A+x,W(τ,1−x,1−y)),
              min(B+z,W(τ,1−z,1−y)))
      max(A,B)+min(τ,1−x,1−y,1−z)
      max(B,A+x+y), or max(A,B+z+y).

  The first two are complementary-diagonal path
  pairings. The third fixes any role in the lifted
  four-cycle and scans its weighted relation lists;
  their combined length is O(m^max(A,B)). For the
  fourth, enumerate/aggregate the T→x→y table in
  m^(A+x). To evaluate the opposite wanted entry
  (T,y), scan y's neighbors in original z, at degree
  m^y, and look up the weighted lifted T–z factor.
  This is a **selective** exact path computation, not
  a scan of all expanded-tuple neighbors. The fifth
  reverses the left and right roles.

All interval bounds hold simultaneously with any degree
ordering: symmetry swaps the hubs and reverses the long
interior sequence, preserving s. Use lower endpoints for
shape axes and fixing costs; use upper endpoints for direct
enumeration. The full short-table cap is applied with the
padded axis bounds 1−a_low,1−b_low and its own threshold,
which safely bounds all actual sizes in that box.
The six-dimensional integer interval checker covers
r=2 and r=3 at 465/256, with hard failure if a unit-width
box was not provably covered. It is not a sampled grid.
No polynomial dependence on number of reported cycles enters.

## Scope and arithmetic

The all-field inequality for W supplies finite rational
bilinear schemes for each of the finite outward-rounded
axis caps, with ε slack. Choose a fixed prime avoiding
their denominators and evaluate the fixed identities over
a large enough prime power; product/chain rules and exact
scalar identities remain valid. All outputs have polynomial
magnitude for fixed role count and O(log m)-bit edge weights.
This gives deterministic word-RAM bounds up to m^ε slack.
No Lean formalization or priority over other exact bipartite
counting work is claimed.

For context, the ordinary weighted colored cycle menu alone
cannot beat 2−1/k for any even length 2k≥10 with this W:
at the uniform degree profile d_i=1/k, any path length ℓ
has recurrence bound min(1+(ℓ−1)/k,(9/4)(1−1/k)).
Some complementary path has length at least k, and the
root cost is also 2−1/k. For k≥5 the square expression is
not smaller. This is a barrier for this menu, not for
general colored algorithms, and is separate from the
unrestricted clique reduction.

The weighted colored kernels also plug into a different published
model without new spasm claims. The cycle reducibility statement in
[ICALP 2025 §1.2.4 and Lemma 3.6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.124/LIPIcs.ICALP.2025.124.html)
reduces unweighted homomorphism counting from C_(2k) and C_(2k+1)
on κ-degenerate hosts to weighted colored cycles of length at most k
on f(κ)·O(n) edges. Thus these C6 and C8 kernels give
Hom(C12), Hom(C13) in f(κ)·O(n^(6578/4096+ε)), and
Hom(C16), Hom(C17) in f(κ)·O(n^(55/32+ε)): for C7 use the
source's odd formula at ω=9/4, namely 12/7 <55/32,
and the shorter cycles are faster. These are homomorphism
counts only. The cited source's separate simple-cycle spasm
audit stops at order ten, so this implication does not
establish simple C12/C13/C16/C17 counts.
