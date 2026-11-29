# Mixed two-terminal rings in a minimal Erdős–Gyárfás counterexample

The conjecture asks whether every finite simple graph of minimum
degree at least three has a simple cycle of power-of-two length.
Suppose the conjecture fails, and let n be the least order of a
counterexample, with no edge-minimality assumption.

A block H below is a finite simple graph with distinct terminals
a,b, both of degree at least two, all other vertices of degree at
least three, and no power-of-two cycle. Its spectrum L(H) is the
set of lengths of simple a–b paths. We require a path between the
terminals. It is not necessary for H to be a block in the
graph-theoretic maximal-biconnected sense.

## Heterogeneous ring condition

Take any sequence of r ≥ 3 such blocks H_i (copies allowed). Use
disjoint copies and identify b_i with a_{i+1} cyclically. If
the sum of |V(H_i)|−1 is strictly less than n, then the additive
set L(H_1)+...+L(H_r) contains a power of two.

Indeed, the new junctions are pairwise distinct. Outside junctions
the degrees do not change; at a junction the neighbor sets in its
two blocks are disjoint, since adjacent blocks meet in exactly one
vertex, so its degree is at least four. The resulting graph is
simple for r ≥ 3. A simple cycle using edges of multiple blocks
must traverse the full cycle of r junctions, because it cannot
repeat a junction and crossing a block is possible only between
its two terminals. Formally, break the cycle into maximal segments
of edges of a single block, and record the sequence of junctions
at the changes. Each segment joins distinct junctions and
corresponds to an edge in the abstract ring on the junctions.
This is a simple cycle in the abstract ring, hence is the whole
ring. Conversely, a choice of one simple terminal path in each
block always gives a simple cycle. Cycles internal to one block
are not of power-of-two length, so minimality forces the claim.
This uses genuine realizable blocks, not just their own repeated
sumset constraints.

The same statement holds for r=2 provided at most one block has
its terminals adjacent. In this case the two blocks meet in both
terminals. There is no duplicate edge, and the two neighbor sets
at either junction are disjoint because at most one block contains
the terminal edge. A cycle using both blocks breaks into the two
paths. If both contain a terminal edge, one can retain the same
conclusion by keeping the shared edge only once, provided the
identified degree is at least three (automatic for terminal
degrees ≥2). Cycles that use the shared edge lie inside a single
block and hence are not dyadic. A mixed cycle avoiding that edge
still uses two terminal paths, so necessity continues to hold. In
this shared-edge case the stronger equivalent sumset claim uses
only paths of length greater than one from both blocks; we do not
use equivalence for the unfiltered sumset.

## Adjacent-shift constraint on a true two-edge cut

In an n-vertex minimum-order counterexample, suppose a two-edge
cut splits it into connected sides H,J with distinct terminals
on each side. Each terminal loses exactly one edge, so all the
block conditions hold. Then, for S=L(H)+L(J):

1. S meets the powers of two (identify both terminal pairs);
2. S+1 meets the powers of two (identify one terminal pair and
   add a single edge between the remaining terminals);
3. S+2 avoids the powers of two (the original two cut edges).

For item 1 use the two-block result, on n−2 vertices. For item
2, the graph is simple on n−1 vertices, the identified terminal
has degree at least four, and the others regain their original
degree via the new edge. Any simple cycle using the new edge
traverses one terminal path in each block. A simple cycle
avoiding that edge is contained in one side because the sides
then meet in a single vertex. Item 3 is exact from cutting and
reassembling the two independent terminal paths with two edges.
If one side has h<n/2 vertices, gluing two copies of that side
with two ordinary cross edges is also smaller; in that case
L(H)+L(H)+2 must meet a power of two.

In particular, a putative spectrum pair with a fixed parity of
S cannot occur across such a 2-edge cut. Item 1 forces one
even element of S, and item 2 forces one odd element. Thus at
least one side has both terminal-path parities. This is a
cross-block conclusion; it does not require each side to have
both parities. If either side is bipartite, the other side
cannot have a fixed terminal parity. This is not a proof that
all minimum-order counterexamples are 3-edge-connected.

## Why same-block tests and density alone are insufficient

Independent review in the interactive Neon xhigh session gave
the following abstract obstruction. Turn any simple torso with
q edges into a spectrum-labeled graph. Fix an integer B≥1 and
a dyadic rational 0<epsilon<1/2, and choose integer exponents
K_i with constant gap D, where 2^D ≥ 4q·2^(B+1)/epsilon, and
2^K_1 is sufficiently large. Put in L_i every integer in each
interval [2^(K_i+t), floor((2−epsilon)2^(K_i+t))], for 0≤t≤B.
Each L_i has long consecutive intervals and high density on B+1
dyadic shells, and r copies of L_i sum to a power of two for any
r≥1: take r entries from the allowed pair 2^K_i,2^(K_i+1),
giving all multiples 2^K_i·s with r≤s≤2r. This is only a
single-block property. Along a torso cycle let i index the
edge of largest K. The positive sum of every other selected
length is below (epsilon/4)2^K_i, so every cycle length
lies strictly between consecutive powers of two.

The same estimate forbids **any** mixed ring with one copy of a
highest-scale spectrum and a number at most q of lower-scale
copies, regardless of torso adjacency. Consequently these
abstract labels cannot all be realized by dyadic-free blocks
if their orders admit even one such three-block mixture.
This does not exclude spectral separation when the mixed ring
fits no smaller-than-n budget, and no realization of the
abstract labels is claimed.

Baseline on minimum-order counterexamples: [Guillaume Ducoffe and Bogdan Dumitru,
Towards a more structured search for Erdős–Gyárfás
counter-examples](https://arxiv.org/abs/2609.28594), Section 2,
uses contraction and one-vertex gluing to prove 2-edge
connectivity and almost biconnectivity. This note puts a
different restriction on legal two-terminal spectra and does
not imply either full biconnectivity or the original conjecture.
The proof above is written; the accompanying replay is a literal
graph control and not a formal Lean proof.
