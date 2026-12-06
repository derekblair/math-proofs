# Prescribed nearly connected partitions of generalized theta graphs

A generalized theta graph is the union of internally disjoint paths between two
fixed poles U and V. A part B of its vertices is *nearly connected* if a tree
with at most |B|+1 vertices contains B. Equivalently, G[B] is connected, or
G[B ∪ {x}] is connected for some extra vertex x.

**Theorem.** Any partition of the order of a generalized theta graph into
positive integers can be realized by a nearly connected vertex partition.
Moreover, each witness requires at most one extra vertex, and that vertex can
always be chosen from the two poles. This also applies to any graph with a
spanning generalized theta subgraph. In particular, the r-th power has a
K_r-factor for each r dividing the order.

## Proof

Let r be a largest requested part. Each branch is a U–V path, written as an
interval of interior vertices. An empty interval denotes the edge UV when
present.

1. **Prepare one part and one possible tail.** If a branch has at most r−2
   interior vertices, take that branch including both poles for the initial
   part. Extend the part to size r by taking whole unused branches' interiors
   and then, if needed, a prefix from U of one more branch. The initial part
   is connected. All still-unallocated vertices now consist of full branch
   interiors and possibly one suffix ending at the V side of a branch. Call
   this suffix the tail. If instead every branch has at least r−1 interior
   vertices, form the initial part from U and the first r−1 vertices of
   one branch. The rest of that branch, including V, is the tail. All other
   unallocated vertices again form full branch interiors.

2. **Make the tail fit.** While the tail is longer than the largest remaining
   requested part, consume that part as a consecutive chunk from the far end
   of the tail (the end away from V). Such a chunk is connected and its
   removal leaves the tail adjacent to V, or containing V if it did before.
   The tail is a subset of the remaining vertices, so this cannot terminate
   with positive tail length and no remaining parts. If any parts remain,
   reserve a largest remaining size for the last part. The tail now fits
   wholly in that last part.

3. **Place intervals in slots.** In an arbitrary order concatenate all the
   remaining full intervals, followed by the tail. Initially give each
   interval abstract slots, with physical orientation unspecified. Cut this
   concatenation consecutively into bins of the remaining sizes, using the
   reserved size last. A bin using slots of at least two intervals
   (with the tail counted as one interval) is called mixed. Color the mixed
   bins alternately U and V in their order; if the last bin is mixed,
   choose the starting color to give it color V.

4. **Choose orientations.** A full interval can meet at most two mixed
   bins. A mixed bin uses either the entire interval or an interval end.
   If the interval meets two mixed bins, those bins are consecutive among
   mixed bins: any intervening bins occupy only that interval. Their colors
   are therefore opposite. Orient every full interval so that a partial
   segment in a mixed bin touches the bin's indicated pole. This is always
   possible: nothing is required of an interval wholly in one bin, one
   partial end gives one orientation constraint, and opposite colors
   make two constraints consistent. The tail already touches V or contains
   it and lies wholly in the last bin, so it obeys the same rule. An empty
   interval contributes no slots.

A bin not mixed is an interval and hence connected. Each mixed bin is
connected after adjoining its indicated pole, if that pole is not already
in the bin. Adding a spanning tree of the resulting connected subgraph
therefore uses at most one extra vertex. Orienting slots only permutes vertices
within a branch; all the parts are disjoint and cover the graph. This proves
the theorem, including arbitrary prescribed sizes and the claimed witnesses.

## Scope and replay

Target: Diwan and Joshi, [Clique factors in powers of graphs](https://arxiv.org/html/2210.17489v2),
Conjecture 1, the prescribed-size version. The general 2-connected case is not
proved here. The proof is constructive; `python3 replay.py` generates the
partition and independently checks vertex coverage, sizes, and literal
connectivity of each part with no extra vertex or one pole. The checker does
not simply assume the orientation constraints. The analytic proof is not
formalized in Lean. This is a family result, not a priority claim.
