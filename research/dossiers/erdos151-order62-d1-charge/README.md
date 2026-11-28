# Erdős #151 at order 62: a strict charge for one-D ghost frames

This is a partial result in the K4-free order-62 search, not a
proof of Erdős #151 at order 62. It does not rule out the local
sender shape. Instead any occurrence of it forces a positive-score
vertex not of this shape.

## Scope and hypotheses

Let G be a 62-vertex K4-free ambient graph of maximum degree 12
with no clean 13-set, and C a nonempty edge-minimal subgraph
Ramsey for the triangle in two edge colors. A clean set induces
no triangle and no G-lone edge (an edge in no triangle of G).
Every core-active vertex has C-degree at least eight. The score
of a vertex is twice the number of core edges in its core link
minus three times its core degree. The known global minimal-core
score inequality is used as an input.

Take a sender w of ambient degree 12, core degree nine, with
14 core-link edges and 14 ambient-link edges. The nine core
neighbors are the old owners. The three other neighbors are
isolated in the ambient link and are called ghosts. Assume all
twelve owners are marked: each has an outside singleton with
a lone edge to that owner. A true D column has exactly two
owners, both linked to the column by lone edges. Assume some
ghost a has true D-degree exactly one. Neither a's core activity
nor the core status of its other ambient incidences is used.
The 12 admissible isolated 14-edge link charts from the order-62
sieve are inputs to this packet, not recomputed here.

## Reduction

1. The standard marked D swaps make the D graph simple,
   triangle-free and K2,3-free. Each old has D-degree at most
   three. With all owners marked, B and one-lone private columns
   are excluded and the 49 exterior vertices comprise the 12
   singleton columns, two-lone D columns, and columns with at
   least three owners. The total owner incidence is at most
   104 (12 times 11 minus twice 14), so D is at least 19.
   If the sole D at a meets an old, the ghost degree sum is
   at most 12; if it meets another ghost, it is at most 13,
   by the marked overlap bound for the other two ghosts.
   Thus D=19, incidences=104, and the other 18 columns
   have exactly three owners. Each owner has ambient degree 12.
   `active9_all_marked.py` regenerates the six D shapes under
   these necessary conditions.
2. The ambient open neighborhood N(a) is a maximum clean
   set. It consists of w, A_a, the sole D_a, and nine
   triple hits. An old owner with D-degree three has four
   known lone edges, hence exactly eight core neighbors.
   Its triple incidences are actual core incidences. Unless
   the old owner is the D_a target, its N(a)-neighbors are w
   and its hits. None are lone; w misses the hits. If its
   hits contain no adjacent pair, inserting the old gives
   a clean 13. Hence it needs at least two hits and some
   pair must be ambient-adjacent.
3. Use the ambient graph induced on the eight **core**
   neighbors of a saturated old. Its marking follows
   monotonically from the core-link obstruction on the same
   vertex set. This distinguishes ambient hit adjacency from
   core-edge membership between hits. A hit has at most one
   neighbor in w's local neighborhood (its one other possible
   old owner). The marked eight-link atlas then implies
   d_w(u)≤3 for an old owner needing an adjacent hit pair; a
   hit with no such chart neighbor implies d_w(u)≤2.
4. Four H=11 support shapes fail directly. If D_a meets
   a ghost, all nine olds are saturated and none is the
   target, so the sum of old chart degrees is ≤27 <28.
   If D_a meets an old t, all olds are saturated, t is
   D-adjacent to all three ghosts, and some hit meets a
   ghost: otherwise those other ghosts would independently
   replace w in N(a). A hit on all three ghost owners is
   impossible, because it and the three ghost singleton
   columns are four independent vertices on three owners
   (the leaf of t is lone-adjacent to each ghost leaf).
   Thus a ghost-supported hit has an old endpoint, whose
   chart degree is ≤2. The other old degrees are at most
   three except target t, whose marked-eight degree is at
   most four. The degree sum is again at most 27.
5. In the two remaining H=12 shapes, exactly one old e
   has D-degree two. Eight saturated olds need at least
   two hits, e needs at least one, and the nine hits have
   18 other-owner slots. If e has one hit it must be
   lone at e, so its hit partner cannot be a chart neighbor.
   Every saturated endpoint of a nonedge hit pair has
   chart degree≤2 by the far-link gate. The independent
   roster matching in `check_receiver.py` gives 18
   necessary hit patterns, all on charts 1 and 38, all
   with e the unique degree-four old. Either every hit
   partner is old and all olds get two hits, or e's lone
   hit uses exactly one ghost slot. If it uses the D_a
   target b, the hit, A_b, D_ab and D_eb are four
   independent vertices on the three owners a,e,b;
   exclude this direction.
6. The same checker enumerates the exact nine outside
   triple supports by local marked-eight masks and actual
   owner-slot budgets. It does not impose old-pair prices
   or use D embeddings or an optimizer. The all-old case
   gives 8,976 masks of weights (1,1,1,1) and 2,472 of
   weights (0,1,1,2) at e's four tails. The lone-hit case
   gives 5,040 masks of weights (1,1,2) at its three
   non-hit tails. These are relaxed data, not actual
   host graphs.

## Strict receiver budget

In the all-old case the two e-hits use chart-adjacent old
partners, so both edges at e are nonlone and the hits
are ambient-adjacent. If e had core degree eight, either
both hits are retained (impossible by the degree-four
ambient marked-eight gate), or one hit's singleton mask
is lost. The induced ambient eight-link would then have
at most 4+3+2=9 edges; every marked eight-link has at
least ten. Thus e is core nine. Its ambient nine-link has
at most four spokes plus four mask edges plus four
triangle-free tail edges; its score is at most −3.
Each of the four chart-neighbor vertices has one tail edge
because the core link has minimum degree two. Hence those
vertices have ambient degree two in the receiver's link.
The triangle-free four-tail table allows at most one
degree-four-or-higher tail. Thus the link has at most
two possible degree-four-or-higher vertices, including w.

In the lone-hit case e has four known lone slots and core
degree eight. Its rooted ambient eight-link has at most
4+4+2=10 edges, so is the unique degree-four rooted
10-edge type. It has two degree-four slots, and e has
score at most −4.

A distinct sender w' using the same receiver has core
codegree four with e, hence occupies one of those slots.
At most two score-one senders can be charged to any one
receiver, leaving that receiver strictly negative. Thus
nonnegative global score and the presence of any such
sender force some other positive-score vertex outside
the class.

## Replay and limits

Run from this directory:

```sh
python3 active9_all_marked.py
python3 check_receiver.py
```

`ReceiverCharge.lean` was checked with Lean 4.34.1 and
Mathlib v4.34.1: the finite marked-eight and tail-cap facts,
and the abstract fibre discharge, use only standard Lean
axioms. The graph assembly, marked D support swaps and
standalone finite packing are not an end-to-end Lean
proof. The positive-k reduction from only three marked
ghosts is intentionally not in this standalone statement.
There is no global order-62 or priority claim.
