# Exact simple-cycle counts from four to below five girths

Let G be simple undirected of fixed maximum degree Δ≥3, with n
vertices, adjacency-list input, and girth at least the supplied
integer g≥3. Put D=Δ−1 and suppose

    4g ≤ h < 5g,       h = O(log n).

There is a deterministic exact algorithm for the number of
unoriented simple h-cycles with bit time

    soft-O(n² + n D^(h/2−9g/1000)).

On connected vertex-transitive input (promise; no automorphisms
supplied) the bound is soft-O(n+D^(h/2−9g/1000)). The same method
covers the supplied-Cayley-edit model described in
[draft #156](https://github.com/derekblair/math-proofs/pull/156),
with bit time

    soft-O(n + k^(281/100) + (k+1)^2 D^(h/2−9g/1000)),

where both base and edited graph have g as a girth lower bound, k
is the number of edge edits, and an efficiently encoded Cayley
base is supplied. No symmetry of the edited graph or recovery of
the Cayley base is assumed. Soft-O hides polynomial factors in
log n and constants depending on fixed Δ. There is no result
claimed at h=5g. This companion is separate from the previously
verified 3g≤h<4g packet at #156.

## 1. Marked words, root visits and quarter roles

A cyclically nonbacktracking closed word of length h<5g visits
each vertex at most four times. This is because each consecutive
repeat gap gives a positive linearly nonbacktracking closed
segment, which has a simple cycle by cutting at a shortest
repeat, and therefore is at least g. The trace T_o at root o
is the same indexed cyclically nonbacktracking walk count as in
the previous proof. At a nonsimple word with q distinct repeated
vertices, assign each index at a repeated vertex v weight

    1 / (q * m(v)),

where m(v) is its multiplicity. The sum over all marks is one.
Rotation to the mark retaining the old offset is a bijection
with the set of repeated-start words times h offsets, even for
periodic words. Thus if M_o is the sum of this weight over such
words starting at o, the simple-cycle answer is

    (sum_o T_o − h sum_o M_o) / (2h).

Dart DP computes T_o in O(nh) arithmetic operations at fixed
degree. Vertex transitivity allows using one root and scaling
its complete correction exactly by n; if needed a BFS finds
the exact girth as in the earlier packet.

For m(o)=2,3,4 split the word at the successive visits to o
into ordered closed arcs. Each length is at least g and no
arc contains o internally. For m(o)=2 count the short-first
order a≤b, multiply by two when unequal, and do not multiply
for equal lengths. Unequal-length swapped arcs are recovered
by rotation at the other repeated root, a distinct indexed
word; equal-length arcs already appear in each legal order.
For m(o)=3,4 keep all ordered length choices and no factor.
If an arc length is <2g, it is uniquely a simple stem with a
rooted oriented simple core, followed by its reverse stem.
Peeling inverse ends proves this; an earlier stem-core meeting
would produce two distinct paths of combined length <g.

Replace any arc of length l≥2g by its two raw NB halves, both
run from o to the same junction before one is reversed. Forbid
returns to o in either half, match the junction, and require
distinct last incoming neighbors to avoid a reversal. No
simplicity or nonroot disjointness is required. At each
original root seam require different incoming and outgoing
neighbors. Every eligible arc is represented uniquely given
its length and fixed lengths floor(l/2),ceil(l/2); every joined
word has exactly its prescribed multiplicity of o. For h<5g
there are at most two long arcs in the twice-root branch,
one in the thrice-root branch, and none with four occurrences.
When treating the twice-root shorter-full-arc branch, split the
complementary longer arc as in the <4g proof. There are at most
four roles altogether. In each role keep its actual consecutive
visit positions, regarding a reversed half as traversed
backwards, and omit the last position of each role. These
nonoverlapping temporal lists partition the h cyclic positions,
including each junction and each root the correct number of
times.

## 2. Fourth-order multiplicities without a new join arity

Split each role's temporal list into blocks of at most
floor((g+1)/2) vertices, hence simple paths of length <g/2.
The number of blocks is bounded absolutely since h<5g and
there are at most four roles. An intersection of any subset
of the blocks is an empty set or a contiguous common path.
Indeed each pair lies in an acyclic union since the lengths
sum to <g, so its common vertices and edges form an interval;
intersect these intervals in any one of the blocks for the
larger subset. Every occurrence of a vertex is in a different
block (the blocks are individually simple).

With S_j denoting the sum of cardinalities of all
j-block intersections, the number of distinct repeated
vertices is

    q = S_2 − 2 S_3 + 3 S_4.

This is the literal identity binom(m,2)−2binom(m,3)+3binom(m,4)
=1_{m≥2} for 0≤m≤4. In particular it gives 6−8+3=1 at a
fourfold vertex even if the entire word is periodic. The
added coefficient is +3, not a one-third divisibility factor.

For one intersection factor of sign/exponent u=1,−2 or +3,
evaluate at each positive z in {1,...,h+1}. Put F(t)=z^(ut)−1
for t≥0 and F(−1)=0. An interval with ℓ vertices has exactly
ℓ−t+1 common subpaths of t vertices, canonical up to reversal.
Weight each such feature by F(t)−2F(t−1)+F(t−2). This
telescopes to z^(uℓ)−1, so add exactly one empty token of
weight one. For ℓ=0 only this token contributes, hence
the empty-intersection baseline is one for all three signs.
If all blocks of a factor are in one role, evaluate that
factor internally; if several blocks are in one of several
roles, its allowed features are from their common subpaths.

To enforce the common feature among participating roles,
choose a fixed spanning tree on those roles. Duplicate its
token on its incident tree ports, with the weight on one
participating role only. Pairwise equality on the tree imposes
one shared token even when the factor involves all four roles.
Keeping a separate key slot per factor gives a typed K3 or K4
join, not a new copy of the factor for each edge, and not
a materialized 4-way feature relation. Number of factors
constant, each local token list polynomial in h. The literal
empty token participates in the same equality rule, not an
unrestricted wildcard. Additional equalities enforce half
junctions. The inequalities for reversal tests are expanded
as 1−equality, using only a constant number of extra slots.

Thus multiplying these expressions yields exactly sum z^q
on legal pure graph tuples. The degree is ≤h; exact
interpolation and weighting by 1/(q m(o)) give M_o.
There is no assertion about graph semantics of mixed tuples
in a signed edit expansion. Only the formal multilinear map
is used there, and mixed terms cancel before the sum of pure
graph evaluations is interpolated. Coefficients, evaluations,
reciprocal weights and finite interpolation have polynomial
in h and log n many bits, since the number of factors is
fixed and each negative-exponent denominator is a power of
a positive evaluation z.

## 3. Two exact join primitives

We use w=281/100, a valid rational square exponent by Strassen.
The signed weighted triangle on three binary relations with
support exponents p1,p2,p3 to base D can be evaluated in
soft-O(D^Z), where, writing t=sum p_i and l=max p_i,

    Z = max{l, ((w−1)t + (3−w)l)/(w+1)}.

For verification, choose a time target D^Z. A port joining
incidence sizes from support caps D^p,D^q is light if either
key fiber has degree at most D^(Z−opposite support exponent).
Enumerate wedges only at their first light seam and probe the
remaining relation, at cost D^Z. Otherwise all-heavy domains
have exponents p+q−Z. If any is negative that branch is empty.
Block a dense multiplication of the remaining two relations
using the smallest of its three dimensions as square side;
cyclic symmetry of the scalar contraction permits it as the
inner dimension. The cost for exponents d1≤d2≤d3 is
D^(w*d1+d2−d1+d3−d1), including output. Substituting the
three heavy domain caps yields the displayed balance.
Raised setup cap l is harmless. All keys and counts may
have arbitrary signs; only supports matter for the split.

For four factors, give the six pair ports variables x_ij.
Factor i is a sparse weighted table on its three incident
ports (a missing port is a singleton). An elementary
algorithm for equal support caps M takes soft-O(M^1.8);
here is the exact split to fix the baseline. Classify every
port value as heavy if both its endpoint table degrees
exceed M^.6, light otherwise. Partition assignments by
their fixed six-port masks, restricting table rows by
those per-value bits. All-heavy port domains have at most
M^.4 values. Join factors (0,1) by scanning each row of
factor 0 and at most M^.8 possible values of factor 1's
other two ports; test table membership, then aggregate
over the four external ports. Do the same for factors
(2,3) and dot their exact projections. This costs
M^1.8 including materialization. In any other mask use
its first light port to join those two roles, yielding at
most M^1.6 rows. Each projected row requests a weighted
intersection of a compound-key fiber from each opposite
role, over the remaining common middle port. If either
requested fiber has ≤M^.2 entries, scan the smaller
and probe the other; cost ≤M^1.8. Otherwise each
retained compound key domain has ≤M^.8 keys. For a
middle value having just ≤M^.8 incident retained keys
on either side, enumerate its pair wedges (total ≤M^1.8)
and probe requests. Remaining middle values number
≤M^.2, dense summing over two compound axes and this
axis gives M^1.8. Masks and the degree cases are disjoint,
so no correction factor is needed. This proof uses no FMM.

We also use the simple exact four-to-three merge: join
any two factors along their shared port, aggregating
over that port and bundling the two external ports to
each of the other roles. This costs at most the product
of their support caps and leaves precisely a weighted
triangle. All consistency constraints between these
two factors have already been imposed, and constraints
to all other factors remain in the bundles.

## 4. A uniform strict saving in every root layout

A short closed arc of length a<2g has support and listing
time soft-O(D^(a−g/2)). List stems of length s and at their
tips list cores of length a−2s by the two-shortest-prefix
half join: a simple half conditioned on its endpoint and
short suffix has a unique prefix of length <g/2 by girth.
The resulting exponent is a−g/2−s. A raw half of length
floor/ceil(l/2) costs soft-O(D^(l/2)), with no reliance on
simplicity. All feature emissions multiply these by only
poly(h).

**Two roots, one short full arc**: role exponents p=a−g/2,
q=b/2,q. The same optimization as #156 applies even at
the larger h: a≤b implies p<2q, and the piecewise affine
formula for Z over a is maximized on g≤a≤h/2 at
h/2−g/(w+1). The breakpoint p=q is no larger for w<3;
restricting to a<2g can only reduce this maximum.

**Two roots, two long arcs**: four exponents p,p,q,q
where p=a/2≥g, q=b/2≥p and p+q=h/2; also q<1.5g, so
q≤2p. If q≤6p/5 use the 1.8 four-star, cost exponent
(9/5)q. At equality q=6p/5 the saving is p/25≥g/25,
and it only increases for smaller q. If q>6p/5, merge
the p roles, then consider triangle exponents 2p,q,q,
with largest 2p. Reading and emitting supports costs at
most D^(2p), smaller than D^(p+q) by q−p. The dense
triangle balance has saving exactly

    (p+q) − (4p+2(w−1)q)/(w+1)
      = ((3−w)/(w+1))*(q−p)
      > (19/1905)g > (9/1000)g.

Both component bounds are exact rational inequalities,
not inferred numerically. This is the slowest branch.

**Three roots, all short arcs**: total support exponent
h−1.5g and largest at most 1.5g. The above triangle
bound is at most
max(1.5g, ((w−1)h+(6−3w)g)/(w+1)). Its saving from h/2
is at least min(g/2, wg/(w+1)) because h≥4g and slope
(w−1)/(w+1)<1/2.

**Three roots, one long arc**: merge the two short roles
having combined exponent P; each long half has exponent
q≥g and P+2q=h−g. Since h<5g, P≤2q. Also
P≤h−3g≤(h−g)/2 and q≤(h−g)/2. If P≥q, the difference
between (h−g)/2 and the balanced exponent is
(3−w)(2q−P)/(2(w+1))≥0. If P≤q, the balance is
q+(w−1)P/(w+1)≤q+P/2=(h−g)/2. Thus merge, setup,
and contraction all save at least g/2 from h/2.

**Four roots**: all four exponents sum to h−2g. Merge
the smallest two; their sum is at most (h−2g)/2 and
each unmerged exponent is at most h−3.5g≤1.5g. The
triple balance is at most 2(h−2g)/(w+1) ≤ (h−g)/2
by h<5g and w≥2. Setup obeys the same bound. Thus
these cases are also strictly below the headline.

Account for poly(h) length/stem choices, tables, and
interpolation points. Fixed recursive exact rational
matrix products add polynomial bit overhead in h and
log n. This proves deterministic correction time
soft-O(D^(h/2−9g/1000)) per root, as claimed.

## 5. Sparse Cayley-edits and a same-input comparison

The existing exact defect trace update costs
soft-O(n+k^w). Use canonical-root normalization and the
formal signed expansion over the changed roles (up to 15
nonempty subsets). Put root-identifying tags on ports
between two changed roles and nowhere else. A set of
changed roles thus agrees on a single root; no base role
is copied. Each changed short arc contains an edit on core
or stem, so anchored listing costs k times its per-root
bound. Each raw half is likewise anchored by selecting the
changed edge occurrence and two outward NB tails, allowing
repetitions except return to its specified root. Dedup
by exact oriented record. These support bounds multiply
by K=k+1. The equal-cap elementary four-star adds K^1.8.
In any merge+triangle branch, the merged support acquires
K² and each remaining role gets K. Thus sum of role
exponents rises by 4log_D K and largest by ≤2log_D K,
and the balancing formula increases by at most 2log_D K,
as does setup. A three-role branch acquires at most
K^(2w/(w+1)), also ≤K². This proves the edited bound.
It is not a uniformly improved edit-time comparison for
all k; its strict saving over explicit rooted per-edit
enumeration holds, for example, at fixed k and growing g.

For a static strict separation, take connected vertex-
transitive regular graphs of true logarithmic girth, such as
the six-regular bipartite [LPS Cayley
family](https://doi.org/10.1007/BF02126799), and choose even h
in [4g,5g), for instance exactly 4g. These are outside the
previous h<4g result without reducing the girth advice.
An explicit rooted balanced-half list in the same input
model really contains Ω(D^(h/2)) simple prefixes: a uniform
NB prefix of logarithmic length has a repeated-vertex
probability o(1). For any fixed possible repeat gap ≥g,
condition on all but the last floor((g−1)/2) steps, so
the earlier vertex is fixed; there is at most one such
short path to it by girth. A union bound over position
pairs gives the claim. The root is fixed for both algorithms.
The additive n term is smaller on this family, so the
D^(9g/1000) saving is polynomial in n. This compares to
actual half-record enumeration, not an all-algorithm lower
bound. Published [general parameterized exact
algorithms](https://doi.org/10.4230/LIPIcs.ISAAC.2018.17)
and [connected induced-set
enumeration](https://arxiv.org/abs/1612.05531) differ in
parameters; no global best or priority claim is made.
The connected-induced-set implementation does explicitly
visit each such set of at most h vertices (see that paper,
Theorem 1 and Section 3). On the same LPS family its work
is at least Ω(n D^(h−1)): a uniform NB path of length h−1
is not only simple but induced with probability 1−o(1).
A chord can close only a gap of length ≥g−1; after exposing
the prefix up to the last floor((g−1)/2) steps, at most Δ
possible earlier-neighbor targets remain, each reached by
at most one such short path. Union bound, including actual
repeats, proves the estimate. An induced path vertex set
has exactly two orderings as a path, so this is a lower
bound on that specified enumerator's actual visited sets,
not on arbitrary published exact counting algorithms.

Replay:

    python3 -I replay.py | diff - CONTROL.log
    python3 -I pasch_replay.py | diff - PASCH.log

The first replay uses scalar exact graph semantics and
independent full NB traversal, verifying all root layouts,
periodic quadruple words, positive and zero fourth factors,
and exact rational overlap/margin checks. The second gives
literal feature routing and signed elementary tensor control.
Neither tests large-input asymptotic runtime or verifies
the theorem in Lean.
