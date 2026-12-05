# Exact retirement width in the linear-record regime

## Model and result

Use the static finite acyclic unary-wrap model. Each canonical slot key
has one designated terminal vertex. From any seed vertex v its full
capability C(v) is the set of canonical slots reachable by free or paid
arcs, including the length-zero path. Each vertex has at most one
incoming free arc. Each paid arc is one independently charged immutable
unary record. Arbitrary derivation depth, helpers, and aliases are
allowed. Trusted clean enrollment, authenticated nonsecret metadata,
atomic erasure, and no rollback or fresh secret issuer are assumed.
At every quiescent cut, the union of capabilities of at most s resident
seeds is exactly the live slots under every independent retirement
order. Only the authorized object-key API is in scope. All useful
persistent secrets are counted; transient within-update seeds are
not. This is not a claim about an arbitrary encoding, multi-source
derivation, secret-bearing metadata, or cryptographic security.

Let n be the slot count and w the wrap budget. For n>=1 and all w>=0,

    s >= ceil((n - floor(w/3))/2).

This bound is exact whenever 3 floor(w/3) <= n. In particular it
gives the entire regime 0 <= w <= n for every n, with no assumption
that the minimal capabilities are pairs. For n=0 the optimum is zero.

For all integers k>=1 there is also a lower bound

    s >= ceil(((2k+1)n - w) / ((k+1)(k+2))).

This compares against the known zero-wrap and positive-wrap protocols
under identical static unary record and quiescent-width assumptions.
Except as stated, no higher-budget optimal curve is claimed.

## Singleton convergence charge for a general capability clutter

Let H be the family of all inclusion-minimal nonsingleton sets among
actual full capabilities; count each distinct set once, however many
aliases it has. Every nonsingleton full capability contains a member
of H. Choose one actual vertex v_H for each H in H. Write d_x for the
number of members H containing a given slot x.

For fixed x with d_x>0 choose one directed path to canonical x from
each such v_H. More precisely, take any union of paths, set each
vertex other than x to one outgoing edge toward x in that union,
and keep only the chosen v_H-to-x paths in this successor graph.
Acyclicity ensures all end at x. The resulting connected in-tree
has one outgoing edge from every vertex except x. Its vertices of
indegree zero are exactly the d_x distinguished roots: all vertices
are on a root-to-x path, and no root can be reached from another
because distinct inclusion-minimal nonsingleton capabilities are
incomparable. Thus indeg(v) summed over all vertices equals the
number of vertices minus one, and the sum of (indeg(v)-1) over
merge vertices (indeg>=2) is d_x-1.

Every merging vertex in this in-tree is reachable from two distinct
v_H roots, one via each of two distinct incoming tree edges. That
assertion uses the one-outgoing-edge choice: a single source path
cannot feed two different incoming edges of a merge. Its true full
capability is contained in both H labels. It contains x, and cannot
contain any further slot: any nonsingleton capability properly
contained in a member of H contradicts minimality, and the two
incomparable H labels cannot both equal the capacity of the merge.
So its full capability is exactly {x}. In particular this reasoning
does not assume H has pair cardinality or that H labels have
singleton intersections.

At each such merge at most one selected incoming edge is free,
so indeg(v)-1 distinct paid edges can be charged there. Different
merges have different destinations. For different slots x and y,
all charged destinations have different literal full capabilities
{x} and {y}, respectively, so no paid edge is counted twice even
when paths reuse helpers or have more than two meeting source
branches. The canonical terminal may itself be a charged merge;
if a helper aliases its singleton capability it is a separate
destination, still charged at most once. Therefore

    sum_x max(0,d_x-1) <= number of actual paid edges <= w.

## Independent live sets and rounding

For each H choose any two distinct slots of H, and use those pairs
as edges in a simple graph G on the n slots, collapsing duplicates.
A G-independent set contains no member H. It follows that when
exactly those slots remain live no usable seed can have nonsingleton
capability, so that cut needs one seed per live slot. Thus
s>=alpha(G). A random uniform order on the slots yields an
independent set of vertices which occur before all their neighbors;
expectation gives

    alpha(G) >= sum_x 1/(deg_G(x)+1).

At every x, deg_G(x)<=d_x. Put D=max(1,deg_G(x)), so that
1/(deg_G(x)+1)>=1/(D+1) and
sum_x(D-1)<=sum_x max(0,d_x-1)<=w. For every positive integer k
the secant through D=k and D=k+1 lies below 1/(D+1) at all positive
integer D, since

    1/(D+1) - (2k+2-D)/((k+1)(k+2))
      = (D-k)(D-k-1) / ((D+1)(k+1)(k+2)) >= 0.

Summing gives alpha(G)>=((2k+1)n-w)/((k+1)(k+2)).
For k=1, ceil(n/2-w/6)=ceil((n-floor(w/3))/2). To see this,
put w=3t+u with u=0,1,2: subtracting u/6 cannot lower the
ceiling of a half-integer (or integer).

## Attainment for the stated exact range

Use t=floor(w/3) disjoint three-slot blocks, followed by free
two-slot blocks and an optional singleton among the n-3t remaining
slots. A triple stores the seed for its exact nonempty live subset.
Use the seven nonempty-subset vertices. The three arcs from full
to pairs all are free. Each singleton gets two incoming arcs from
pairs; choose one free and pay one. There are exactly three wraps
per triple. A two-slot block has the same subset construction
with both of its arcs free. Each block uses a single seed while
nonempty. Its legal retirement derives its child or erases its
last seed; commit this in the same trusted atomic transition.
There is no re-enrollment, state rollback, or cross-block route.
The peak is t+ceil((n-3t)/2), as desired. This peak occurs already
with all blocks nonempty at clean setup completion.

## Strict strengthening at integral higher secant endpoints

The following additional obstruction holds for the same arbitrary
graph. If k>=2, w>n and

    p = ((2k+1)n - w) / ((k+1)(k+2))

is an integer, then peak p is impossible; the bound is at least
p+1. The conclusion also applies to any feasible equality at k>=3
even without stipulating w>n; the proof shows w>=2n is necessary
for such an equality in the first place. This is a strict-endpoint
strengthening, not an exact higher-budget optimum.

Suppose a peak p attains the secant. For ANY choices of the H
representatives, all inequalities in the lower-bound chain are
equalities. Every graph degree is k or k+1, by the exact secant
difference, and the singleton-merge charge sums to w. A member
H of size greater than two is impossible: choose its representative
to omit x in H. Then deg_G(x)<=d_x-1, whereas deg_G(x)>=k>=2.
At x the inequality max(0,deg_G(x)-1)<=max(0,d_x-1) is strict,
a contradiction. Thus H consists exactly of the graph edges.

Equality in the random-order lower bound forces G to be a disjoint
union of cliques. Otherwise one component has an induced path
a-b-c, obtained by taking the first three vertices on a shortest
path between nonadjacent vertices. Put these three ahead of the
rest in the order. The remaining vertices' indicator outcomes
do not depend on the order within the three, while the three
give one local minimum if b is first and two if a,c precede b.
The random independent-set sizes therefore vary, so their expectation
is strictly below alpha(G). Hence in equality the cliques have size
k+1 or k+2, their number is p, and since w>n some size is >=4
(for k=2, all size 3 would give w=n).

All paid edges of the actual graph were charged in the singleton
in-trees above; otherwise the saturated total charge could not
equal w. The selected in-tree for x has exactly d_x-1 paid
edges: it already required that many, and any extra edge ending
at a singleton {x} could not have been charged elsewhere. After
deleting its paid edges it has d_x free components, each a directed
path (at most one incoming and one outgoing free edge). Each of
the d_x chosen roots lies in a different free component, since
a common directed path would make two roots comparable. Every
vertex of that tree is therefore a free descendant of one chosen
pair root containing x.

If a nonsingleton v has |C(v)|>2 and reaches x, take a v-to-x
path and consider the source of its first paid edge, or canonical
x itself when no edge is paid. This vertex is in the selected
x-tree: in the paid case the destination has exactly capability
{x}, hence this edge was charged in that specific tree. Consequently
the considered vertex has both v and a chosen pair root as free
ancestors, and free ancestors are linearly ordered. The pair root
cannot be an ancestor of v because C(v) has more than two slots.
So v is a free ancestor of a chosen pair root containing x.
It follows that C(v) is the union of the labels of its free-descendant
chosen pair roots. In particular a nonsingleton capability (including
an exact pair) cannot meet a clique in exactly one slot.

Fix a clique Q of size m>=4, and keep an arbitrary triple T of
its slots and one arbitrary representative slot from each other
clique live. Every other clique needs a separate singleton seed:
no admissible nonsingleton capability reaches its single live
representative. Peak p therefore leaves at most one seed to
cover T, whose full capability must be exactly T. This holds
for all triples in Q. For each such seed the set of free-descendant
chosen pair roots is a subset of the edge set of T and contains at
least two pair roots. These marker sets are laminar by the same
free common-ancestor argument. Distinct triples intersect in at
most one edge, so their marker sets are disjoint, as they cannot
be nested. But 2 binom(m,3)>binom(m,2) for m>=4, contradiction.

For example, when 3 divides n and n>=12, a first improvement to
peak n/3-1 requires w>=n+13. The basic k=2 line gives w>=n+12,
and the exact-endpoint obstruction rejects equality. This does
not assert that n+13 records suffice.

## Comparison and replay

The local-minimum independent-set bound is the classical Caro--Wei
bound; its one-line proof is included. The novel proof step in
this scoped work is the singleton convergence accounting for
a general minimal full-capability clutter, followed by the strict
saturation structure. The complete-subtree precedent
[Naor--Naor--Lotspiech](https://eprint.iacr.org/2001/059)
and [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
are distinct: neither is an assumed proposition, and there are no
claims about cutting KEM ciphertext bytes or production security.

Run `set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
The controls are finite independent checks, not an all-graph proof or
end-to-end Lean verification.
