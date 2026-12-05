# Pendant plateau reversal for directed disjoint shortest paths

**Theorem.** Directed k-DSP on strictly positive real arc weights
has an exact deterministic n^{O(k)} algorithm if the original
shortest-path support overlap graph is a star or a star forest,
with **no restriction on the size of a distance-tie bucket**.
The input and exact comparison/addition model are those of
[Cao–Qi–Wang](https://arxiv.org/html/2611.34013v1#S11).
More generally, apply the [exact-two frontier](../vertex-frugal/EXACT-TWO.md)
with any kept forest T. The exponential bits charged to kept
edges incident to a degree-one label can be removed. Keep static
ever-used bits at globally marked vertices as before, and the
existing pair bucket bits for interior kept edges. The remaining
bound is n^{O(k)} 2^{B'}, with

    B' = |M| + sum_{e not in T} |A_e|
             + sum_{e in T with both endpoints nonpendant} μ_e.

Choose one designated reversing leaf in a two-vertex component
(the other endpoint never temporarily reverses). The proof works
already without the vertex-frugal refinement by keeping dropped-edge
histories. It does not solve the unrestricted linear exponent.

## One pair involved in a pendant sweep

Use the original forest bipartition and base orientations. Fix
a kept pendant edge, with moving leaf i and anchor j. On that
edge retain the signed difference δ from the previous frontier:
it is nondecreasing in the base orientation along both labels.
Use θ=π_j if the anchor goes forward, or θ=−π_j if it goes
backward. θ increases strictly along the anchor support.

The base levels of ordinary leaf positions and the anchor are
their δ values (DONE has +∞). When they differ, the earlier
token on that edge can be consumed with the usual comparison.
When both are at c, before consuming either token on this edge,
open a plateau phase for the leaf, with current unconsumed
leaf vertex v recorded. Guess the last vertex u of the leaf's
c-plateau in **base order**, and the first vertex z after it.
Require δ(u)=c and either a base-oriented arc u→z with δ(z)>c,
or that u is the base terminal and z=DONE. The unconsumed
leaf portion within this plateau is now processed in the
**opposite of its base orientation**, starting at u and stopping
after consuming v. Its original leaf arc choices are restricted
to δ=c; its last endpoint and continuation were already guessed.
If u=v this is one vertex. Unsuccessful guesses have no valid
plateau path.

Because δ is constant here, each original leaf arc in that
plateau is tight in the anchor potential as well: the two
potential increments equal the positive arc weight. The
temporary leaf orientation agrees with the anchor's **base**
orientation. Thus both active tokens strictly increase θ at
level c. Use the ordinary earliest-token rule in θ while both
remain at c, rejecting a collision if their current vertices
coincide when one is about to be consumed. If the anchor leaves
c, finish the active phase without comparison on this edge.
When the leaf reaches and consumes its recorded endpoint v,
resume its base sweep at z, at strictly higher δ or DONE.
The reconstructed base order inserts the constructed plateau
path in reverse, between v and the verified exit u→z. All
original shortest-path arcs remain label-restricted.

## Why no older shared vertex is forgotten

The leaf's **base level** is c throughout an active phase, even
if its physical cursor is moving in reverse base order there.
That level can never decrease, and can leave an active c only
for a strictly higher level. The anchor's base levels never
decrease. While the leaf is not active, equality has to open a
phase before the anchor or leaf consumes any vertex of that level.
If the other token has strictly smaller base level, the larger
one cannot consume before it catches up or passes. Consequently
an ordinary leaf consumption at level c with the anchor already
above c cannot collide with any earlier anchor consumption:
an earlier anchor consumption at c would either have required
the leaf already above c, or taken place in a c-phase, after
which the leaf is never ordinary at c. The symmetric argument
covers an anchor consumption when the ordinary leaf is above.

All comparisons for potential collisions in an active shared
level occur in its single plateau phase. Neither endpoint could
have consumed a vertex of c before opening that phase: the leaf
had not reached c, or was already waiting at equality (and if
the anchor was below c it was not yet processing c). While both
remain in c all consumption follows the common strictly increasing
θ order per path. If one consumes a vertex the other may later
reach, the latter is either currently equal (and rejected)
or strictly later in θ (so it cannot reach that vertex).
Ties at different vertices are harmless since any following arc
strictly increases θ. If an endpoint finishes this level before
the other, its last consumption was still synchronized; the
remaining endpoint cannot later hit an already consumed vertex,
and the endpoint that left can never return to c in base level.
If the anchor moves to a higher level, its future is disjoint
from the active plateau on this edge. Thus no pendant bucket
history is needed. Each leaf has just three positions at most
(cursor, plateau end, and later resume).

## Mixing pendant and other edges

Open any required tied pendant phases before consuming a token
blocked on their activation (there are at most k simultaneous
open phases). Treat each active pendant comparison as the
above local rule: at equal base level use θ; if anchor is above,
the phase endpoint can move, and the anchor is free on this edge.
In the ordinary unequal case use the base comparison. Interior
kept edges use the original pair bucket rule with no changes.
The active leaf has no other kept edges, so reversing it cannot
invalidate an interior invariant. Every strict blockage is still
one orientation of an edge of the kept forest. Thus there is a
selectable sink whenever any token remains, after finite opening
steps. Same-vertex ties reject when processed. Histories of
globally marked vertices enforce dropped interactions regardless of
local scheduling order. No vertex can repeat within a label:
the original reconstructed path is a concatenation in its support
DAG, and any concatenated directed repeat would be a directed cycle.

With a fixed witness, each opening guesses its true finite plateau
boundary, including the exit, and each consumed token follows that
witness. Thus completeness holds for a canonical scheduling choice;
soundness follows from the invariants and reconstructing the
oriented arcs. The number of cursor combinations is n^{O(k)}
(one to three coordinates per label); only nonpendant bucket and
global history subsets contribute B' bits. The onset of a phase
opens a single label state and guesses at most n² possible pairs,
so transition time per state is polynomial. No numerical scale
assumption on the positive weights is used.

## Exact controls and verification

star_check.py is a proof-of-concept for stars without dropped
edges: 2,965 exact small graph comparisons, including 383 examples
with a nontrivial pair tie, with 870 YES cases. Separately it
checks 18 low-tie and 18 high-tie cyclic stars from the actual
original shortest path supports. In the high-tie family the
center forward distances along an N-arc leaf strand grow with
the same unit increments as that leaf. Thus N+1 shared vertices
lie in one tie, and all interior star vertices share a cyclic SCC
via the expensive leaf returns. The YES case has a direct center
bypass; the NO case has none. Replay numbers are correctness
controls, not timings. This implementation does not verify the
general pendant-forest composition or the full theorem in Lean.
