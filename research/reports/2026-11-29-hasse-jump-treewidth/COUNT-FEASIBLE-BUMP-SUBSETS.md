# Counting feasible required-bump sets at bounded Hasse treewidth

**Theorem.** In deterministic $2^{O(t\log(t+2))}n^{O(1)}$ time,
given an $n$-element poset whose undirected Hasse graph has treewidth
$t$, compute the number by size of subsets of covers that can
simultaneously be required to be bumps in a linear extension.
The same parameter dependence counts, ranks, and unranks feasible
sets of maximum total binary-encoded edge weight. It does not count
linear extensions, even when optimal.

A bump is a consecutive pair comparable in the poset, necessarily
a cover. A set $S$ of prescribed covers can be realized if and only
if its chosen indegrees and outdegrees are at most one and the directed
quotient formed by contracting its directed paths is acyclic. Indeed,
a realization must put each directed path in one consecutive block.
Conversely a topological order of the quotient expands to a realization.
The original Hasse orientation is acyclic, so the chosen components
are paths (allowing singleton vertices); an unselected edge within
such a path would contradict the cover property, since it would
shortcut a path of at least two covers. Thus there are
$k=n-|S|$ quotient blocks and no loop. We may equivalently require
a real rank on each input vertex with equality on selected arcs
and strict increase on unselected arcs. This is exactly a strictly
order-preserving rank on the quotient, with different incomparable
blocks allowed to tie.

## The cancellation identity

Fix $S$ satisfying the degree conditions. If its quotient has a
cycle there is no rank assignment. Otherwise its valid rank types
(weak orders of the block ranks) correspond to successively removing
nonempty subsets of the current sources of the quotient DAG, from
minimum rank upwards. A chosen source batch need not contain all
sources, but each chosen source has no predecessor from that suffix;
conversely, every such batch yields a valid prefix for the order.
If $g$ is the number of batches, then
$$
\sum_{\text{valid rank types}}(-1)^{k+g}=1 .
$$
Induct on $k$. The empty quotient contributes one. If there are
$b\ge 1$ current sources, for each nonempty batch $A$ the residual
quotient remains acyclic and has signed sum one by induction.
The additional sign is $(-1)^{|A|+1}$, so the sum is
$\sum_{a=1}^b\binom ba(-1)^{a+1}=1$. This proves the formula.
Equivalently it is the $q=-1$ specialization of [Stanley's
order-polynomial reciprocity](https://math.mit.edu/~rstan/pubs/pubfiles/22.pdf),
Proposition 2.1: a rank type with $g$ classes contributes $\binom qg$ to the strict
order polynomial, and the weak order polynomial is one at $q=1$.

## Signed DP

Use a nice tree decomposition with an empty root/leaves and each
original Hasse edge introduced exactly once. As in the optimization
algorithm, a state holds a weak order of rank tokens for all bag
vertices, and two selected degree bits per vertex (incoming and
outgoing). It is the same $2^{O(t\log(t+2))}$-size state space.
The standard degree and equality/strict checks are unchanged.

For the counting value, fix concrete real values for the visible
rank classes in their given order, and sum over all partial
selected sets leading to the state. Each hidden weak-order cell
of ranks of forgotten vertices contributes a sign $(-1)^d$
where $d$ is its number of rank classes not tied to a visible pin.
Also multiply by $(-z)^s$ for the $s$ selected edges introduced
in the piece. The fiber sign means exactly the elementary signed
weak-order integration of the URM algorithm: extra visible pins do
not change a child's signed fiber; independent hidden fibers
multiply at common pins; projecting visible classes has sign
$(-1)^h$ for the number $h$ of whole value classes lost.
For completeness, these follow respectively from
$(1+x)^a(1+x)^{-(a+1)}=(1+x)^{-1}$ counting insertion of
$a$ new pins, the signed Delannoy identity
$D(i,j)=-D(i-1,j)-D(i,j-1)-D(i-1,j-1)=(-1)^{i+j}$
for merging two hidden ordered chains with ties, and the fact that
each projected-away pin class becomes one free open-gap dimension.
All of these are relative to fixed remaining pins. If some original
visible token survives with the same value, its class is **not** lost.

The transitions are:
- **Introduce vertex:** insert its rank in an existing class or an
  open interval among ranks, set degree bits to zero. It is still a
  pin, so no sign yet. Coincidences with ranks hidden in the child
  are included in the extra-pin identity.
- **Introduce arc:** try both discrete branches. Selected requires equality
  and available degree capacities and multiplies by $-z$;
  unselected requires strict increase and contributes 1. This is a discrete
  selection at exactly one node.
- **Forget:** restrict the weak order and drop the degree bits.
  Multiply by $-1$ iff the forgotten token was the only token of
  its rank class in the bag.
- **Join:** both children have exactly the same visible vertices,
  hence the same rank order and numeric pins. Sum the degree bits
  and reject a sum above one. Multiply child values since their
  edge sets and hidden coordinate sets are disjoint. The signed
  Delannoy identity already counts possible coincidences between
  hidden ranks of the children. In this DP no additional visible
  token merging is needed at a join (unlike the URM forest summary).

Each concrete selected set and actual real rank assignment specifies
a unique tuple of discrete choices and visible weak orders throughout
the nice decomposition. There is no additional choice of a block
ordering witness, and a vertex introduced in different child branches
has one shared rank pinned at their join. Local checks therefore
enumerate exactly the global rank and selection constraints. At
the empty root a rank type having $g$ classes contributes
$(-1)^g(-z)^{|S|}$; multiply the whole result by $(-1)^n$
to obtain $z^{|S|}(-1)^{k+g}$. The cancellation identity now
counts each feasible $S$ exactly once. The empty poset contributes
the polynomial 1.

The degree is at most $n$, and signed integer coefficients have
polynomial bit complexity: for fixed visible pins their absolute
values are bounded by the number of all actual subsets of processed
edges times all weak-order cells of at most $n$ variables and
at most $t+1$ pin classes, namely $2^{O(m+n\log(n+2))}$ where
$m$ is the number of covers. Thus neither the arithmetic nor
the decomposition preprocessing changes the parameter exponent.

## Weighted optima and conditioned decisions

For arbitrary signed binary weights on covers, first run the
ordinary maximization preorder DP, keeping its numeric maximum
for every state. Then run signed counting with factor $-1$ per
selected edge and retain only transitions attaining the respective
numeric state maximum. Any globally maximum (S), together with
**each** valid ranking of it, induces locally maximum partial
objective values: replacing a nonmaximum piece by a better
witness with the same state preserves all outside degree and rank
tests, after an increasing real relabelling of the new witness to
the existing visible pinned values. This would strictly improve
the global selection, contradiction. Conversely a surviving root
witness has maximum numeric weight. Hence signs still cancel
exactly to one for each weighted optimum. Do not choose a
“maximum nonzero signed term” in intermediate states; cancellation
there need not preserve numeric maxima.

Any prescribed bit prefix of selected/unselected covers is handled
by restricting that arc's introduce branch. A forced-unselected
cover still must impose its strict inequality; it is not removed
from the poset. Given the baseline optimum, the conditional count
of global optima is the conditional optimum count if its numeric
optimum equals the baseline, zero otherwise. Process input covers
in a fixed order, asking for the count of the next 0-prefix (0
before 1): unranking compares and possibly subtracts this count,
ranking sums it whenever the supplied optimum has next bit 1.
There are only $O(m)$ such conditional computations and the
treewidth does not change. This ranks **edge selections**, not
linear extensions or necessarily exact full bump sets. For example,
the empty required subset is always feasible even in a chain
where no extension has an empty complete bump set.
