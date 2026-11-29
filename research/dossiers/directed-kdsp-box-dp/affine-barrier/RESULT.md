# Every balanced affine cut can cost linearly many token crossings

The question is whether an affine replacement for a coordinate box
split could give (O(k)) crossing arcs in a balanced recursive
separator for general positive-weight directed (k)-DSP. No, even for
(k=3), even allowing a normal chosen after observing the actual
solution and arbitrary assignment of vertices on the cut. This is an
obstruction to this one separator strategy, not to Question 11.1 of
[Cao, Qi, and Wang](https://arxiv.org/html/2611.34013v1#S11), and
not a hardness example: the constructed shortest-support graph is a
DAG and the desired shortest paths are individually unique.

## Construction and lower bound

Use three labels, (i=0,1,2). For any (N≥ 3), path (i)
has (N) old vertices at stages (r=0,…,N-1). Set
(s_r=8·64^{N-1-r}), (ε=1/8). The (i)-coordinate
of an old position (z^{i,r}) is zero. In the other two coordinates
(in a fixed increasing order), the position is
((s_r,ε s_r)) if (r) is even, and
((ε s_r,s_r)) if (r) is odd.
Both other coordinates decline strictly along path (i), hence
all differences (z_i-z_j) are nondecreasing as required. Scale
is exponential in (N); all input arc weights are positive
integers of (O(N)) bits. No bounded-word-weight claim is made.

An affine cut of projective position space has form (w· z=t)
with (w≠ 0) and (Σ w_i=0). Put (M=max|w_i|>0).
There is one positive and one negative coefficient with magnitude
at least (M/2): if the maximum belongs to one sign, the other
sign has total magnitude at least (M) split between at most
two coordinates. Take path (i) to be the third coordinate.
At alternating stages its projections are strictly positive and
strictly negative, and have respective magnitude at least
((1/2-ε)M s_r=(3/8)M s_r). At every old point, regardless
of owner, the absolute projection is at most ((1+ε)Ms_r).

Assume each side has at least (N) old vertices (one-third
balance), counting any on-plane vertices on their assigned side.
Set (j=ceil(N/3)-1). On the side farther from zero (on
either side if (t=0)), every assigned point has absolute
projection at least (|t|). Only (3j<N) old points lie at stages
(r<j). Consequently (|t|≤(9/8)M s_j). For all (r<j), on
the chosen path both sign margins are at least
((3/8)M s_{j-1}>(9/8)M s_j≥ |t|). Thus its first (j)
points still alternate strictly across the shifted cut:
at least (max(0,ceil(N/3)-2)) crossing path arcs.
Even if all six new terminals are counted in the balance
instead, the same argument uses at least (N-4) old vertices on
each side, giving a linear bound with a changed constant.
A cut merely tangent to the old range, or a cut balanced by an
arbitrary supplementary mass concentrated elsewhere, is not covered.

## Positive-integer directed shortest paths

For each old vertex (v=(i,r)), choose
(Q_h(v)=L+r+z_h(v)), where (L) dominates all position coordinates.
Use unit edges on the old chains. For label (h), add a private
source with arcs of weight (1+Q_h(v)) to every *foreign* old vertex
and to its own first old vertex. Add a private target accessible
only from its own last old vertex, at weight (T-1-Q_h(last)),
where (T>1+max Q_h). No other arcs occur. The exact distance
from source (h) to every old (v) equals (1+Q_h(v)): every
relevant source arc attains the bound directly, own chain steps
raise the own potential by exactly one, and any foreign chain step
raises it by at most one. Thus every old position agrees projectively
with the advertised one even after capping distances at (T).
There is a unique path from source (h) to target (h), namely the
whole own chain plus endpoints, and it has length (T). The
3-chain tuple is disjoint.

Run `python exact_check.py`: Dijkstra checks exact distances and
unique shortest routes, and rational 2D arrangement enumeration
checks every projection order and every split of a single tied
level for (N=3,5,7,9,12). Actual minima are 1,3,4,6,8
crossings, respectively. The analytical certificate above does
not depend on the finite scout, and no runtime lower bound,
solver-output novelty, or answer to Q11.1/Q11.2 is asserted.

## A bounded arrangement cannot repair the split

The same proof works with a smaller-side mass (b) in place of
(N): it forces at least max(0,ceil(b/3)-2) crossing old arcs.
If (L) affine cuts together partition all old vertices into
cells of at most (2N) vertices, choose the majority side of
each cut. Their joint intersection has size at least (3N)
minus the sum of the cut minority sizes; hence some cut has
minority at least (N/L). Across the whole arrangement there
are therefore at least max(0,ceil(N/(3L))-2) distinct old arcs
between cells, even if a single arc crosses several cuts. This
also holds for arbitrary ties assigned once per cut. It remains
a restricted separator barrier, not a bound on nonaffine splits.
