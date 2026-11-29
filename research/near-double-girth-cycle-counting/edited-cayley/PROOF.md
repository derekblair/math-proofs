# Exact simple-cycle sensitivity near girth with a supplied Cayley base

Let H be a fixed-degree simple Cayley graph on n efficiently
encoded group elements: multiplication, inversion, and label lookup
cost polylog(n) bit time. Let G be a simple graph on the same labels,
differing from H in k undirected edges (insertions plus deletions).
Both graphs have maximum degree at most a fixed Δ≥3 and a supplied
common girth lower bound g≥3. Write D=Δ−1, and h=2g+C=O(log n)
with 0≤C<g. The exact number of unoriented simple h-cycles in G is
computable deterministically in

    soft-O(n + k^w + min(
      (k+1) D^(g/2+C),
      (k+1)^(2w/(w+1)) D^(w g/(w+1)+C/2))),

where w is a fixed available exact rational square matrix
multiplication exponent below 3 (2.81 suffices by Strassen).
Soft-O hides polynomial factors of log n, with Δ fixed. The graph G
need not be transitive, regular, or connected. This is an augmented
input model, not an algorithm that finds the Cayley completion from
unlabeled adjacency lists. If h<2g, the trace step alone suffices.
There is no claim at h=3g or of global priority.

## 1. Trace by a defect resolvent

Use both orientations of edges in H or G as a common dart index set.
Let B_L be the ordinary nonbacktracking matrix of L, padded by zero
rows and columns at darts not in L. For h≥1 its trace power counts
oriented indexed cyclically nonbacktracking closed h-walks. Let Q be
the coordinate inclusion of the O(k) darts incident with endpoints
of edited edges. A changed transition contains a changed dart, and
both its darts are incident with their shared vertex, an edited
endpoint. Hence B_G−B_H=Q E Q^T for an explicitly known local matrix E.
Over formal power series let

    R(z)=Q^T (I−zB_H)^(-1) Q,       P(z)=z E R(z).

By the matrix determinant lemma the ratio det(I−zB_G)/det(I−zB_H)
is det(I−P(z)). The coefficient of z^j in
z(d/dz) sum_(t=1)^h trace(P(z)^t)/t is trace(B_G^j)−trace(B_H^j)
for each 1≤j≤h. This is the logarithmic determinant derivative;
one can prove the series identity directly by differentiating each
trace power and using cyclicity of trace. No numerical determinant,
factorization, or eigenvalue approximation is involved.

A sparse directed-edge recurrence computes all B_H^j rows for a
generator's identity-origin dart in O(nh) arithmetic operations.
There are constantly many generators. A query row associated to
(u,v) is obtained by left-normalizing to (1,u⁻¹v) and translating
the column labels by u⁻¹. For absent darts, positive powers are zero
and the constant coefficient is literally the identity. The base
trace is n times the sum of the canonical generator diagonals,
and the O(k² h) remaining queries construct R. Multiply k×k
truncated series matrices, for example by ordinary coefficient
convolution and fixed exact rational matrix products, to compute
the traces of all h truncated powers. This costs soft-O(k^w).
Path counts have O(h log Δ) bits. A trace coefficient has at most
2^O(h(log(k+1)+log(h+1)+log Δ)) magnitude even without using
sparsity, and denominators in the final sum divide h!. A fixed
recursive exact multiplication scheme has polynomial-in-log(n)
bit growth here. Thus trace time is soft-O(n+k^w), for both signs
of edits and even when G is disconnected.

## 2. The graph correction as a formal multilinear sum

For h<3g a cyclically nonbacktracking word visits each vertex at
most twice: consecutive visits form a nonempty linearly
nonbacktracking closed subwalk, hence contain a simple cycle and
require at least g steps. Mark a repeated position and rotate to
it, retaining the original offset. For a word with q distinct
repeated vertices there are 2q choices of mark. If M_{L,o} is the
sum of 1/q over repeated-start words at o, the exact answer is

    (trace(B_L^h) − (h/2) sum_o M_{L,o})/(2h).

This marking identity counts indexed rotations correctly also
for periodic walks. Split a repeated-start word at the next
return to its root. Its closed linearly nonbacktracking arcs
have lengths a,b≥g and a+b=h. Each arc consists uniquely of a
simple stem and an oriented simple cycle (its core), followed
by the reverse stem. Peel inverse first/last edges to see this:
the core has length <2g; a stem-core collision would give two
distinct simple paths of combined length at most a/2<g.
For seam-legal arcs with stem lengths s,t the weight denominator is

    q = |V(core A)∩V(core B)| + s+t + [s+t>0].

A nonroot stem vertex repeats already in its own arc, so cannot
appear in the other one. The final indicator handles the root
if not both cores contain it.

Use the two rooted correction algorithms in [draft #156](https://github.com/derekblair/math-proofs/pull/156).
Their algebraic shape is central here. For given lengths and
stems the first is a fixed bilinear contraction of signed feature
records. A forest overlap is a collection of path components.
Common contiguous undirected subpaths are matched, with
second-difference weights that telescope to the power sums of
the values z^ℓ−1 of component sizes ℓ. Newton identities express
the overlap factor z^|intersection| as a constant-degree
sum of equal-key dot products. Each core is split into at most
seven paths of length <g/2, so overlaps of unequal cores have
at most 49 components. Identical cores are excluded by an
extra exact core ID key and added back with their known weight.
Interpolate the pure evaluations and apply the linear weight 1/q.

The second correction lists the shorter full arc A and two
half paths B,C of the longer core, with each half recording its
whole long stem and common join vertex. A/B and A/C ports use
the forest moments; B/C key equality covers the stem and join,
and a fixed-degree signed vertex-minus-edge polynomial excludes
unwanted interior intersections. The shared endpoints in A's
overlap are counted once by the factor z^-1 for each matched
endpoint (via a two-label subset expansion and nonzero evaluation
points). This is a fixed trilinear weighted triangle contraction.
Use a≤b and a factor 2 if a<b. Both correction methods can impose
seam inequalities by a constant expansion of products 1−δ_uv:
an equality appends its neighbor label at the relevant pair's
key (A/B or A/C in the trilinear method). This avoids a separate
global loop over neighbor patterns introduced by new edges.

**No common-girth assumption about H∪G.** Treat each correction
as a formal bilinear or trilinear map on arbitrary signed bags.
The pure evaluations for H and for G are correct by their
individual girth promises. Mixed terms in a signed expansion
need not have legal overlap semantics. They cancel formally
before interpolation of a pure answer. This is why an insertion
and deletion that replace a locally short cycle in the union
do not invalidate the algorithm.

## 3. Enumerating signed changes

Normalize every root o to the identity by left multiplication
by o⁻¹, keeping a separate root tag when necessary. The normalized
base bag is the same at every root. A changed rooted record
contains an edited edge. List records of H using deletions with
weight −1, and records of G using insertions with weight +1;
deduplicate within each signed host by the full oriented
record and root. This is exactly the signed bag difference.

A near-girth core of length m through a prescribed vertex is
listed in soft-O(D^(m−g/2)): join its two simple half paths
at equal endpoints. For a fixed terminal, a half's prefix
of length <g/2 is unique after guessing its short suffix
backwards; two different prefixes would make a shorter cycle.
This bounds total join volume as well as enumeration. If an
edit lies on a core, enumerate through one endpoint, filter on
the edge, select the stem attachment, and enumerate its s-edge
stem. If it lies on the stem, enumerate stems containing the
edit (choose its position, orientation, and two tails), then
enumerate the core through the tip. For total arc length a,
either work bound is soft-O(D^(a−g/2−s)), at most
soft-O(D^(g/2+C)). In the three-role method the long half plus
its stem is a single simple path of length floor(b/2) or
ceil(b/2), specified cut position known. Enumerating it through
one edited edge costs soft-O(D^(b/2)). These listings include
all changes, not just records already present in the base.

## 4. Transfer without copying base records per root

For a bilinear cell write its two bags at root o as X+δ_o and
Y+ε_o. The sum is nB(X,Y) plus the sum of
B(δ_o,Y)+B(X,ε_o)+B(δ_o,ε_o). Preaggregate canonical base
keys once, probe only changed keys for the first two terms,
and join the latter using a root tag. Thus total correction
time is soft-O((k+1)D^(g/2+C)), with no n-fold arc enumeration.

For a trilinear cell use the analogous expansion in seven
nonempty subsets of changed roles. Put the common root tag
only on ports between two changed roles, so all changed
entries come from one root and no canonical base role is
copied. If only one role changes then aggregate it over
all roots. The underlying rooted sparse weighted triangle
has role support caps soft-O(D^p), soft-O(D^q), soft-O(D^q)
where p=a−g/2 and q=b/2. Light-port enumeration and a heavy
rectangular product yield exponents
(w(p+q)+q−p)/(w+1) for p≤q and
(2(p−q)+2wq)/(w+1) for p≥q (see #156). They maximize at
w g/(w+1)+C/2 over a. Increasing all three caps by k+1
shifts both p,q by log_D(k+1) and either exponent by
(2w/(w+1))log_D(k+1). Record counting above supplies exactly
these enlarged caps. Root tags and signed values are simply
typed join keys and field entries. This proves the second
bound. All feature tuples have fixed length and O(log n)
labels per subpath; exact interpolation and reciprocal
weights have polylogarithmic bit complexity.

## 5. Comparators and controls

The [Ihara trace and determinant primitive](https://scholar.harvard.edu/files/mkempton/files/nb_walk_paper.pdf)
does not count simple cycles. General exact algorithms of
[Björklund et al.](https://doi.org/10.4230/LIPIcs.ISAAC.2018.17)
and [Giscard et al.](https://arxiv.org/abs/1612.05531) do not
use the supplied-Cayley sparse-edit promise. Do not claim
that this implementation beats every exact algorithm on
all inputs.

A same-input comparator is exact sequential edge updates,
solving each focused edge by an explicit rooted balanced-half
splitter in soft-O(D^(h/2)) time after the identical base
precomputation. For a concrete strict separation, take the
fixed-degree six bipartite [LPS Cayley family](https://doi.org/10.1007/BF02126799),
with true girth at least (4/3−o(1))log_5 n. Give g=floor(log_5 n),
set C=floor(g/10) and k=ceil(n^(1/3)) deletions. With w=2.81
the new bound is soft-O(n). Some such connected edited
instances force Ω(kD^(h/2−O(1))) half records in the explicit
comparator: choose k ordered distinct nontree edges uniformly.
A fixed candidate half at the focused edge is simple because
its length including that edge is below the true girth, and
conditional on that edge its previous deletion probability
is O(kh/n)=o(1). Thus expected surviving volume has the stated
order. Preserve the spanning tree; nonzero o(n) deletions
give degree defects and hence nontransitivity. This separates
the explicit enumeration, not all possible update algorithms.
For comparison of the two new branches, on the same family
C≈0.6g, k≈n^0.1 give exponents about 1.185 (trilinear),
1.2 (bilinear), and 1.4 for the explicitly enumerating update.

Run node replay.js | diff - CONTROL.json. The independent
semantic control checks defect support and all trace powers,
lists all changed records by edge anchors and compares with
per-root full differences, checks signed two/three-role sums
and compares final counts with simple-path brute force on
seven inputs. It does not benchmark FMM or implement the
asymptotic feature emitters, and is not a Lean proof.
