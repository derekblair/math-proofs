# An exact temporal model for cheaper exchanges, and a packing barrier

Work in progress on [Cao–Qi–Wang Question 11.2](https://arxiv.org/html/2611.34013v1#S11),
not a width bound. The two statements separate genuine chain configurations
from an abstract nonrepetition relaxation.

## Serial blocks and temporal returns

Choose an ordered sequence of nontrivial cyclic permutations on subsets of
k labels. A time layer allows each label to stay, at cost zero, or a label
on the layer's cycle to switch along its directed successor arc. Assign a
real cost to each switch, with negative total on every layer's cycle.

**Equivalence.** These prescribed cycles can be cheaper exchanges on a
sequence of pairwise separated chain sub-configurations, ordered the same
way on every label, if and only if costs can be assigned as above such that
every temporal walk returning to its initial label has nonnegative cost.
A walk uses at most one arc per layer. It is enough to check returns from
the first to last layer because missing prefixes and suffixes can stay.

For necessity normalize the first and last potential vector of each label
by subtracting its own coordinate. The native normalized motion is
coordinatewise nonincreasing, and that coordinate remains zero. A switch
cost is the maximum coordinate increment from normalized starting vector
to normalized ending vector. This is the paper's max-increment length
after subtracting offsets that cancel around any exchange permutation.
Across successive blocks a stay or a connecting segment has no positive
increment in any coordinate. On a temporal return to h, sum the
h-coordinate increments. It starts and ends at zero, and each increment
is at most the corresponding cost. Hence there is no negative return.

For sufficiency build the finite layered graph. For each h take shortest
distances (x_h(t,i)) to label i at every layer t from a private virtual
source. Give it a zero-cost arc to initial h and arcs of large positive
cost to all other initial labels. A number larger than the sum of the
absolute switch costs suffices. The graph is acyclic so all these distances
exist; (x_h(t,h)=0) since zero stays are available and no temporal return
is negative. Every stay enforces componentwise nonincrease of the label's
vector (X_i^t=(x_h(t,i))_h). Every switch cost bounds the maximum
coordinate increment from (X_i^t) to (X_j^{t+1}). Use copies of those
vectors as successive first/last vertices of the corresponding
sub-configurations. Add a common scalar to all coordinates, strictly
increasing in the order of first/last endpoints, to break any zero-motion
ties within a chain. Those scalars cancel from the deficit of a full
exchange versus the native matching. Thus every prescribed cycle is
strictly cheaper, though individual switch costs need not equal the new
max-coordinate lengths.

Consequently the maximal serial obstruction length is an exact finite
temporal optimization question. The standard factorial cap is immediate:
apply every prefix as a permutation, and a repeated prefix product
would give a contiguous sequence of full exchanges returning all labels,
with negative total cost. This yields a bound of at most (k!-1)
negative layers. For transpositions alone the upper bound is exactly
k(k−1)/2, since two uses of the same pair produce a negative
total over the two two-switch returns for that pair.

That transposition bound is attained. Order all pairs lexicographically
as ((i,j)), i<j. For (L=k^4+2), assign switch costs (L^{k-i}j)
on i→j and (-L^{k-i}j-1) on j→i. A nontrivial returning walk has
a minimum visited label i. It cannot start there and return: all switches
incident to i lie in a single consecutive stage, with each higher neighbor
used once. Otherwise it enters i from j, leaves towards j'>j, and cannot
visit i again. The pair contributes at least (L^{k-i}-1). Before this
entry there are no other switches of the walk, and all later switches
involve smaller exponents and have total absolute cost below this gain.
The return is nonnegative. The stdlib replay constructs the exact
potential matrices and verifies the transposition advantages through
k=50 (1,225 serial exchanges). These blocks need not be nonsortable.

## Exponentially many abstract nonrepeat odd-cycle blocks

Use m diamonds in a chain with endpoints (a_0,ldots,a_m). Each diamond
has two internally disjoint length-two paths between adjacent endpoints.
Close the chain with one additional edge (a_ma_0). There are (3m+1)
labels. For each of (2^m) bit words choose one path per diamond; together
with the closing edge the chosen pairs form an odd cycle. These are
abstract designated cheap-pair graphs, not yet geometric configurations.

For each bit position h, the graph with both branches of diamond h
removed is bipartite: all local diamond cycles have even length, and
the closing edge is not on a cycle after this removal. Choose a
bipartition c_h. On label i, order all words lexicographically after
XORing position h by (c_h(i)). Two words differing first at h have
no common pair in that diamond. Every common pair is in the bipartite
graph for c_h and its two labels order these words oppositely. Thus the
family passes the exact pairwise nonrepetition condition for swaps
from Lemma 7.2, and every block is abstractly nonsortable (it has an
odd cycle of designated cheap pairs). This proves that using only
that condition and abstract order consistency cannot give a polynomial
packing bound.

This is **not** an exponential geometric packing or width lower bound.
For the particular order encoded by the replay, all pair costs are
geometrically realizable for m=1,2, while m=3 is ruled out by a
52-row rational Farkas certificate. Its exact checker fixes each
label's own coordinate to zero, enforces all remaining own coordinates
nonincreasing along the prescribed order, and bounds max-increment
switch costs by linear inequalities. Negative pair sums are normalized
to at most −1 by one global scaling. The retained dual combines
nonnegative multiples of valid inequalities to give 0 ≤ −1; no
floating-point solver is needed to check that certificate once row
indices are reconstructed. This blocks this ordered realization only,
not every geometric realization of the diamond graph.

## Replay and next step

Run `python serial_replay.py` and `python odd_pack.py` (SciPy is used
for the two primal searches and sparse matrix construction; the saved
m=3 dual replay uses exact rational arithmetic). The second checks
the abstract order property up to 512 blocks on 28 labels. The math
here is not end-to-end Lean. The next target is a combinatorial bound
or a longer exact realization for the general serial temporal problem,
and a geometric obstruction that couples nonaligned orders beyond
pairwise swap nonrepetition.
