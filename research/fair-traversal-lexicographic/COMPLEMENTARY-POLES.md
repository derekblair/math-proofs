# Complementary Hamilton-path 4-poles preserve the whole deletion interval

A simple-deletion schedule in a connected quartic loopless multigraph is
a spanning connected even subgraph obtained using each distinguished edge
at most once. Its uniform deletion parameter p means that every edge is
omitted with probability p. This is the sufficient simple model for fair
traversal at p=1/9, not the full 2/4-degree multigraph criterion.

A four-port gadget has four port vertices of degree 3 and all other
vertices of degree 4. Assume for each of the three partitions of the
ports into two pairs, its internal edges partition into two Hamilton
paths with those endpoint pairs. In any loopless quartic skeleton,
replace any vertices by such gadgets, joining each original incidence
to its own port. Then the original and expanded graphs have exactly the
same feasible uniform simple-deletion parameters throughout 0≤p≤1/2.
This is also a 4-edge-cut gluing rule with a gadget shore and an
arbitrary other shore.

**Proof.** Contracting the gadgets gives the reverse implication with no
change to external probabilities, parity or connectivity. Conversely
sample the original schedule. In a gadget with all four external links
kept, keep its entire internal graph. If two links survive, keep the
fixed path between those two ports from the decomposition for this
pair and its complementary pair. Each gadget stays internally
connected and the sum of internal and external degrees is even at
each vertex. For each complementary pair of boundary states, their
probabilities are equal: if q_S is the probability of deleting pair S,
then for any size-two S the expected number of deletions in S equals
2p, while the probability of exactly two deletions anywhere equals
2p; their difference equals q_S−q_{S^c}. In the two opposite states,
the kept Hamilton paths are complementary internally. Thus each such
state class contributes exactly q_S to every internal deletion
marginal, and summed over the three classes this is p. All link-edge
marginals were unchanged. The allowed interval p≤1/2 is sharp for
quartic deletion schedules because each vertex loses at most 2 of its
4 incident edges.

These replacements preserve 4-edge-connectivity if the gadget with one
extra root incident to all four ports is 4-edge-connected. In fact the
Hamilton path hypothesis implies the rooted graph has two edge-disjoint
Hamilton cycles, so this condition is automatic. If a cut splits only
one gadget and crosses ≤2 global edges, let a and b count its ports on
either side. The internal gadget cut size is at least max(4−a,4−b)
because either side, paired with the other side and marker root, forms
a rooted-graph cut. If a≠b the contribution is at least 3, impossible;
if a=b=2 the internal cut can contribute 2. In that last case all
external links must remain on their port sides to yield global cut
size 2. Then the unexpanded vertices or unsplit gadgets must occupy
both sides, and the corresponding graph with original gadget vertex
assigned to one side would have a cut of size 2, again impossible.
If a global cut splits at least two gadgets, each contributes at
least 2 internally, so it cannot have size 2.
If none splits a gadget, a global cut is already a skeleton cut.
All global cuts are even and connectedness is evident. Replacing
every vertex removes all parallel links from a loopless skeleton.

## Exact examples

K4 (four ports) and K(3,4) (larger shore as ports) both satisfy the
hypothesis by port relabeling. For the latter, with ports 0–3 and
centers 4–6, use paths 0,4,2,5,3,6,1 and 2,6,0,5,1,4,3.

Deleting any vertex from the square of a cycle C_n, n≥5, also yields
such a gadget of arbitrary size. Relabel as vertices 0,…,m−1, m=n−1,
with edges of differences 1 and 2, and the additional edge {0,m−1}.
The ports are 0,1,m−2,m−1. The complementary paths are:

1. Pairing 01 | (m−2)(m−1): the ascending even chain, joined at the
   top to the descending odd chain; the descending consecutive path
   from m−2 to 0, followed by the long edge to m−1.
2. Pairing 0(m−2) | 1(m−1): the path 0,1,…,m−3,m−1,m−2;
   the complement ascends odds up to the last available odd ≤m−2,
   crosses to the greatest even ≤m−2, descends evens to 0, then
   ends by the long edge to m−1.
3. Pairing 0(m−1) | 1(m−2): if m is even, take the consecutive
   ascending path and the complement links the two parity chains by
   the long edge. If m is odd, take the path
   0,1,…,m−4,m−2,m−3,m−1 and its complement
   1,3,…,m−4,m−3,m−5,…,0,m−1,m−2.

All endpoints and edge partitions follow directly from the segments.
These gadgets are closed under internal replacement at non-port
vertices by any gadget of the same kind, by replacing each visit
along a path with the path through the prescribed ports. If the
replacement is at a port, the inherited external incidence acts as
its missing entry or exit and the same argument applies.

The 70-vertex Meredith graph and the doubled-spoke Petersen skeleton
therefore have the same **exact** maximum p=9/20. This sharpens the
earlier p≤1/4 sufficient lift without altering the distinction
between simple-deletion and full multigraph fairness. The doubled
Petersen witness is the same two orbit-averaged masks, and its
absence of a Hamilton cycle gives the matching upper bound. This does
not claim 9/20 as the optimum of a multigraph-allowed relaxation.
The construction and optimum are preserved by any iterated partial
or full replacements above.

## Primary-source context

* [Thomassen–Zamfirescu](https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p334.pdf)
  describe Meredith's K(3,4) extension and its use in Hamiltonicity.
  The proof here concerns preservation of the exact fractional parameter,
  a stronger different claim than simply preserving Hamiltonicity.
* [Carr–Ravi](https://www.contrib.andrew.cmu.edu/~ravi/fourthirds.pdf)
  and the [Boyd et al. proof](https://drops.dagstuhl.de/storage/00lipics/lipics-vol176-approx-random2020/LIPIcs.APPROX-RANDOM.2020.61/LIPIcs.APPROX-RANDOM.2020.61.pdf)
  use 4-cuts or splitting off and give exact 2/3 uniform covers of
  G−e by spanning 2-edge-connected subgraphs, not necessarily even.
  Their complete splitting results preserve lower cut-connectivity
  but not the requirement that a schedule must cover the split vertex.
* [Boyd–Sebő](https://arxiv.org/pdf/1705.02385) Theorem 2 yields exact
  3/2 times a subtour point by combining 1-trees and parity joins,
  then filling slack by adding double copies. Those tours and that
  padding need not preserve maximum degree four; even dominance by
  degree-bounded tours would not by itself give exact equal marginals.
  Their later 10/7 bound is on a structural subclass. None of these
  results directly establishes the schedule proved here.

The standard-library replay certifies 759 complementary path witnesses
and Meredith constructions at p=9/20 and 1/9, including literal expanded
Hamiltonian cycles. No Lean verification or arbitrary-core theorem.
