# Exact simple-cycle counts below four times the girth

Let G be a simple undirected graph of maximum degree at most a
fixed Δ≥3, given by adjacency lists. Write D=Δ−1 and let g≥3
be a supplied girth lower bound. For h=2g+C=O(log n) with
g≤C<2g, its exact number of unoriented simple h-cycles can
be computed deterministically in

    soft-O(n² + n D^(w g/(w+1)+C/2)).

On connected vertex-transitive graphs, with transitivity
promised but no automorphisms supplied, the bound becomes

    soft-O(n + D^(w g/(w+1)+C/2)).

Here w denotes any fixed available exact rational square
matrix multiplication exponent in [2,3); 2.81 suffices
by Strassen. The soft notation hides polylogarithmic
factors, including fixed constants in the feature expansion.
The result covers the whole interval 3g≤h<4g even when g
is the actual girth. The h<3g bounds in
[draft #156](https://github.com/derekblair/math-proofs/pull/156)
were previously available. The new proof also works below
3g, with the three-visit branch empty. It does not directly
cover h=4g, unbounded h/g, or unrestricted input models as
a speed record.

In the separately supplied-Cayley-edit model of #156, H and G
share labels with efficient Cayley group multiplication and
left normalization, G differs from H by k edges, and both
share the supplied g. Then throughout the same 3g≤h<4g interval
the exact count takes

    soft-O(n+k^w+(k+1)^(2w/(w+1)) D^(w g/(w+1)+C/2)).

No symmetry of the edited graph is assumed.

## 1. Weighted marking, including periodic words

Let T_o count length-h cyclically nonbacktracking closed words
indexed at o, with orientation and positions retained. A sparse
dart recurrence for each first dart, with a final closing-seam
test, computes T_o in O(nh) arithmetic operations. Any positive
repeat gap in a cyclically nonbacktracking word is at least g:
a shorter positive closed segment would have a shortest repeat
subsegment giving a simple cycle of length <g. Loops and immediate
reversals are forbidden. Thus each vertex occurs at most three
times among the h cyclic positions if h<4g.

For a nonsimple word let q be its number of distinct repeated
vertices. For each marked repeated position at vertex v assign
weight 1/(q m(v)), where m(v) is its occurrence count. The total
weight of the choices is exactly one. Rotate a marked position
to the start, retaining the old start offset modulo h. This
is a bijection with a repeat-started word and one of h offsets.
It is a bijection on indexed objects, not an assertion that
rotations of a periodic word are distinct. Write M_o for the
sum of 1/(q m(o)) over the repeat-started words at o. Then

    # simple unoriented h-cycles = (sum_o T_o − h sum_o M_o)/(2h).

In a transitive graph all summands are equal, and g itself can
be computed by one BFS when not supplied (girth equals the length
of the shortest cycle through the chosen root). Specifically
min(d(u)+d(v)+1) over nontree edges gives g: it is at least the
girth since each edge and its BFS-tree path gives a cycle no
longer than that value; a shortest cycle through the root has
a nontree edge whose two BFS distances sum to at most g−1.

## 2. The two root types

**Twice at o.** There are two successive closed arcs with lengths
a,b≥g, h=a+b. Enumerate with a≤b; when a<b multiply by two (the
other order is rotation to the other root position), and when
a=b retain both orders without a factor. The shorter arc A has
length a≤h/2<2g. It is uniquely a simple stem, oriented simple
core cycle, and reversed stem. This follows by peeling matching
reverse first/last darts; the remaining core is cyclically
nonbacktracking, positive and <2g, hence simple. An earlier
stem vertex on the core would supply two distinct simple paths
from that vertex to the core tip, with combined length at most
a/2<g. The stem is itself simple. Both seams at its attachment
must avoid reversal.

The longer arc is NOT required to have a simple core.
Represent it by two linearly nonbacktracking walks B,C of
length floor(b/2), ceil(b/2), respectively, both starting at o
and orienting toward their common join d. Reject each record
if o occurs after its first position. Their end labels must
match, and their last incoming neighbors must be different.
The actual long arc is B followed by reverse C; there is also
one nonbacktracking seam with A on each side of o. These three
tests ensure a cyclically nonbacktracking word. No restrictions
on repeated nonroot vertices or B/C overlap are made; they
belong to the nonsimple correction being counted. This
decomposition is unique given the ordered short-first word
and fixed half lengths. Its temporal visit lists are A with
its last root omitted, B with d omitted, and reverse C with
its last root omitted. They partition all h cyclic positions.

**Thrice at o.** Split at the three visits into three ordered
closed arcs of lengths a,b,c≥g. Each length is ≤h−2g=C<2g,
so each is a simple stem and core as above. Enumerate all
ordered length triples; there is no rotation factor. The
three cyclic seams must all avoid reversal. The three visit
lists omit the last root on each arc. This is a unique
representation of every triple-rooted word.

Each candidate role depends on its own graph edges and vertices
only. A legal join produces exactly the two or three prescribed
root occurrences: none of the closed arc records has an internal
root, and neither raw half record ever returns to its start.

## 3. Segmented multiplicities and three-role keys

Partition each temporal visit list into consecutive blocks
of at most floor((g+1)/2) vertices. The blocks do not overlap
in time and retain their graph-path order. Each is a simple
path of length strictly below g/2. At most eleven blocks total
are needed because h<4g and each of at most three role lists
can contribute one rounded-up block. The same fixed number
of blocks for each role is known from its length.

For any fixed vertex v, its m(v) occurrences occupy distinct
blocks. Therefore its repeat indicator is exactly

    1_{m(v)≥2} = binom(m(v),2) − 2 binom(m(v),3)

for m(v)≤3. Summing over v gives

    q = sum_(pairs of blocks) |common vertices|
        − 2 sum_(triples of blocks) |common vertices|.

The pair or triple common vertex-edge subgraph is always an
empty set or a contiguous path. For a pair this is because
the union of the two short paths is acyclic (total length
<g) and forest paths are unique. For a triple, fix the first
path and intersect its two intervals with the others: the
common interval is their intersection, and its edges are
common to all paths.

Here is the exact finite feature expansion for the relevant
weight. Fix z in {1,...,h+1}, and a factor z^(uℓ), where ℓ is
the size of one block intersection and u=1 or −2. Put
F(t)=z^(ut)−1 for t≥0, and F(−1)=0. The identity

    z^(uℓ) = 1 + sum_(t=1)^ℓ (ℓ−t+1)
                                [F(t)−2F(t−1)+F(t−2)]

follows by telescoping. A common path interval of ℓ
vertices has exactly ℓ−t+1 common contiguous subpaths of
t vertices; encode every such subpath by its vertex list
up to reversal. Thus a factor is the sum of an empty
token of weight one and one possible common feature of
each length with its displayed weight. A factor contained
in a single role can be evaluated directly on that record.
If several blocks of a factor belong to one record, its
choices are restricted to their actual common subpaths.

For each factor touching two or three roles, pick a fixed
spanning tree on its touched roles. Each row copies its
chosen token to every incident tree edge of that factor.
Matching equality on these edges forces one common token
on all the touched roles; on just one role put that token's
weight. The three relations still have one key for each
of their two triangle ports: the key is the concatenation
of all applicable named factor slots. Multiplying the
factors by expansion and collecting identical rows is
therefore a single signed weighted triangle contraction,
or a constant number when handling seam exclusions.
No ternary tuple materialization is hidden in a factor:
each role chooses from its own paths and copies tokens,
and there are only constantly many block pairs/triples.
This costs poly(h) emitted rows per original record.

Seam tests of the form u≠v use 1−δ_uv and hence a constant
number of extra equality slots across incident roles.
The join at d in the twice-rooted case is ordinary equality
on the B/C port. Root-neighbor names need not be pre-binned
globally. For pure host tuples the resulting polynomial
sum is sum z^q. Interpolate the degree-≤h polynomial and
apply 1/(m(o)q) to its coefficient at q; q≥1 in these
branches. Negative exponents within individual factors
are evaluated only at positive z and have exact rational
coefficients. Products/denominators involve only constantly
many polynomially many-bit factors in h, including the
finite interpolation matrix and reciprocal weights.

## 4. Complexity of the rooted joins

An oriented short core of length l through a specified vertex
can be listed in soft-O(D^(l−g/2)) by joining balanced simple
halves. For a fixed endpoint, each half has at most
soft-O(D^(ceil(l/2)−g/2+O(1))) choices: enumerate the short
suffix backwards and the remaining prefix of length <g/2
is unique by girth. This pays for explicit half pair and
disjointness checks as well as enumeration. Choosing stems
of length s costs O(D^s) and the corresponding core exponent
is a−2s−g/2; total exponent is a−g/2−s.

For a fixed twice-root length/shape cell, the three support
caps are soft-O(D^p), soft-O(D^q), soft-O(D^q), where
p=a−g/2 and q=b/2 here denote support exponents.
No simplicity filtering of B,C is needed for these listing
bounds: their total nonbacktracking record caps still depend
only on their length. In a sparse weighted triangle, for
desired exponent z discard a light port by enumerating
its wedges and probing the opposite table. At a seam between
supports D^x,D^y, a light incident fiber of the D^x role
has size at most D^(z−y), so all such wedged pairs cost
soft-O(D^z); partition by the first light seam. Remaining
all-heavy key domain size on that seam is at most
D^(x+y−z). Block a dense product using square multiplication:
for axis exponents d1≤d2≤d3 this costs
D^(w*d1+(d2−d1)+(d3−d1)). If any port cap exponent
is negative, no all-heavy branch is present. For a
formal cutoff <1 the light part there simply contains
no nonempty degree.

In the (p,q,q) case balancing gives, respectively,

    (w*(p+q)+q−p)/(w+1)       if p≤q,
    (2*(p−q)+2*w*q)/(w+1)    if p≥q.

Both cover reading the support tables; for the second use
p<2q, from a≤b. Maximizing over a+b=h, g≤a≤b, gives
z*=w*g/(w+1)+C/2. The two formulas are affine on either
side of p=q; both endpoints a=g and a=h/2 have the
displayed value, and the breakpoint is no larger for w<3.

For the three-arc case the sorted support exponents satisfy
p1+p2+p3=.5g+C, p3≤C−.5g. Smallest-axis blocking balances at

    z3=((w−1)*(p1+p2)+2*p3)/(w+1).

If this is below p3, raise the exponent to p3 for reading
the tables; if a heavy dimension would be negative it
disappears instead. Both z3≤((w−2)g+2C)/(w+1) and p3
are below z*, using C<2g and 2≤w<3. Thus the triple-root
branch is cheaper in the same asymptotic model. Each
length and stem category and interpolation grid contribute
only polynomial factors in h. Polynomial bit growth in
h,log n follows from exact bounded coefficients and a
fixed recursive rational multiplication scheme. Together
with trace DP and one or n roots this proves the bounds.

## 5. Supplied Cayley completion and sparse changes

Use the already verified [Cayley defect trace procedure](https://github.com/derekblair/math-proofs/pull/156):
the nonbacktracking transition matrix differs only on
O(k) defect darts, so its exact truncated log-determinant
update costs soft-O(n+k^w) after constant canonical-root
transfer arrays. The new correction is trilinear in both
root branches, so canonical normalization and the exact
seven-term signed delta expansion also apply. In any
term attach a root tag only to seams between two changed
roles, which enforces one common root without copying
canonical base records. A genuine mixed-host tuple need
not satisfy girth; only the formal trilinear evaluation
is used on mixed rows, which cancel before interpolation
of the pure sum.

Every short closed arc change is found through an edited
edge as before: anchor either on its core or on its
stem, choosing the other part as a rooted extension.
This costs soft-O(k D^(a−g/2)) for the short role (and the
corresponding bound for any triple-root short arc).
A changed raw NB half walk contains a changed edge:
choose its occurrence, direction and two outward NB
tails, filtering no return to its own root afterwards.
Do not filter intersections between the tails. Dedup
by the literal oriented word, so multiple occurrences
of the edit are not overcounted. Bounds are
soft-O(k D^(floor/ceil(b/2))). Thus multiply all role
caps by K=k+1. In either rooted triangle exponent
formula this adds (2w/(w+1))log_D K to the balancing
exponent, and setup adds only log_D K. The rank update
plus these bounds gives the stated Cayley-edit result.

## 6. Matched asymptotic comparison and replay

An exact rooted balanced-half solver explicitly lists
D^(h/2+O(1)) candidate paths in a fixed-degree regular
host in the near-girth regime. The existing general
exact subgraph methods of
[Björklund et al.](https://doi.org/10.4230/LIPIcs.ISAAC.2018.17)
and [Giscard et al.](https://arxiv.org/abs/1612.05531)
use other parameters; the nonbacktracking trace alone
does not count simple cycles. The present comparison
is to actual half listing and previous corrections
on the same input, not a global lower bound.

Specifically, take any fixed-degree connected vertex-
transitive high-girth family with true g=Ω(log_D n),
e.g. the six-regular bipartite
[LPS Cayley graphs](https://doi.org/10.1007/BF02126799)
with g≥(4/3−o(1))log_D n. Use the *actual* g and even
h just above 3g or up to, for example, 3.5g. A uniform
NB prefix of length ceil(h/2)=O(log n) is simple with
probability 1−o(1). For each possible repeat gap ≥g,
expose the prefix through the last floor((g−1)/2)
steps of the gap. At most one such short NB suffix
can reach the earlier vertex (a cycle of length <g
otherwise), so the conditional repeat probability is
at most D^-floor((g−1)/2), and a union bound suffices.
Consequently the explicit half-listing comparator
actually emits Ω(D^(h/2)) rooted records. The new
one-root correction exponent is exactly h/2−g/(w+1);
the n term is smaller on this LPS example. This is
a strict polynomial separation within the genuinely
new h≥3g range; choosing an artificially low girth
advice is not part of the comparison. In particular
at h=3g the formula improves the earlier subcubic
one-root special correction exponent 1.5g to
(1.5−1/(w+1))g wherever that benchmark applies.

Run python3 -I replay.py | diff - CONTROL.log. The
independent scalar control compares the exact repeat-
start sets and corrected totals against brute graph
walks, includes periodic words, non-simple halves,
cross-role triple hits, and checks literal rational
factor identities and anchored NB edit records.
It does not implement or benchmark the asymptotic
matrix-multiplication backend, and is not a Lean proof.
At h=4g the three-occurrence formula no longer works:
a girth cycle traversed four times gives binom(4,2)
−2binom(4,3)=−2 instead of one at each vertex.
