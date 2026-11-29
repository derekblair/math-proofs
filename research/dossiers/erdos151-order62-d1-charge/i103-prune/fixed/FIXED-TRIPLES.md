# Exact triple projection and shared BASE discharge for all twelve I103 charts

Continue the [blocker-capacity sieve](../I103-BLOCKERS.md) for the three
one-unmarked ghost patterns 41, 47, 52 with P22, I103, no Cp, and no
ghost–ghost D edge. On **all twelve admitted source charts**, an actual host in this branch
must have a pre-existing BASE type at a saturated old. The capacity
argument below lets these sources pay one unit into the existing
shared budget. This is not order-62 closure or a strict surplus bound.

Regenerate all labeled D placements and degree-eleven owner choices with
the previous exact census. Keep the residual assignments after its
unconditional capacity exclusions and its implications under no BASE.
Identical rows (support ID, chart ID, degree-eleven owner, and all twelve
physical D masks) are deduplicated. All alternative atlas roots and
triples are accounted for by a linear relaxation of each fixed row.

## Projection

For every possible exact owner triple T, use a real nonnegative
multiplicity x(T). Its upper limit is three: columns with the same
support form a clean set (common owner forbids lone edges and
triangles), and they replace the three owners of T. At each owner the
sum of multiplicities equals 12 minus its degree deficit, the common
source spoke, its owner-chart degree, its A singleton and its D degree.
An independent triple consisting exclusively of saturated olds is
impossible: its column can be added to the original clean set N(w)
without making a lone edge or triangle.

At each saturated old use one weight-one mixture of rooted marked-eight
options, excluding all four pre-established BASE (kind, degree) types.
The rooted far-mask multiset has to agree with the x projection onto
that owner's old chart neighbors. Every option includes all assignments
of the named chart neighbors to the abstract root neighbors. An option
must accommodate the number of full separated owner blockers, by the
previous b-matching bound. Full separated u/v also require two distinct
joint large columns. Variables for impossible mask types are absent,
and a variable's bound can be tightened by the maximum number of its
mask slots in any surviving option. Mixing options and allowing
fractional x only relaxes the host constraints.

Two additional families of rows are used:

* For four owners Q, all large columns with support inside Q are clean:
  each pair shares an owner and any three share an owner, so a lone
  edge or a triangle of those columns is impossible. Any D-star on Q
  can be added to those columns; every D support intersects each
  triple and carries a lone incidence at the intersection, hence
  cannot meet its column by an exterior graph edge. The D-star
  columns are pairwise nonadjacent. This whole clean set replaces
  Q, so its total size is at most four.
* For an owner v and an independent set W of old owners not adjacent
  to v, and each with a positive chart degree, start with N(v).
  Retain w; delete its other members that meet W, then add W. The
  spokes from w to W are nonlone, and all other cross edges are
  removed. This is clean. Thus the number of deleted vertices is at
  least |W|−[v has degree 11]. The deleted owner vertices are the
  union of W's chart neighbors within N(v); the deleted exterior
  columns are the D pairs from v to W and the large columns
  incident to v whose support meets W. A singleton cannot hit both.

## Certificate and replay

The exact contradiction counts, across all three support IDs, are:

| Chart | Contradictions |
|---|---:|
| 1 | 44,928 |
| 7 | 22,848 |
| 11 | 2,424 |
| 13 | 24,288 |
| 15 | 12,600 |
| 16 | 864 |
| 18 | 8,064 |
| 19 | 9,640 |
| 20 | 13,248 |
| 26 | 23,136 |
| 35 | 9,840 |
| 38 | 6,144 |
| **Total** | **178,024** |

Pass chart no-BASE rows from the projector
in a sorted order. The packed bank fixes the SHA-256 of this exact
list. The independent verifier reconstructs every integer coefficient
row A·x≤b, includes variable upper limits, and sums the certified
nonnegative rational multipliers. Each combined left coefficient is
nonnegative and the combined right side is strictly negative. This
contradicts x≥0. An empty option pool is a direct finite contradiction.
The initial model discovery was numerical, but the released proof
checker uses no optimizer and no floating point.

Run `python verify_bank.py` here inside the dossier, with Python 3
and a C++17 compiler. The original archive hash, atlas tables and
prior census are reused. The new XZ banks store positive integer
multipliers obtained by clearing denominators and dividing common
factors. The old gzip JSON format remains supported. The graph-level
proof and certificate replay are not end-to-end Lean. I104 placements
and other order-62 branches are not claimed by this packet.

## One shared budget, including these BASE payments

For each new source choose one saturated old BASE receiver. Its four
known ambient lone spokes force core degree eight and ambient degree
twelve. Root the receiver's ambient graph induced on those eight
actual core neighbors at the source's core position. This is the same
atlas and same negative receiver budget used in
[ALL-MARKED-CHAMBER.md](../../ALL-MARKED-CHAMBER.md). Using the ambient
edge count is conservative for the core score.

The new payment is an ordinary BASE unit, not an optional high slot.
In kinds 0, 1 and 3, the existing Lean table
[H14MixedSlots.mixed](../../H14MixedSlots.lean) puts all BASE positions in
its A group and requires no A–A nonadjacency or degree limit. New I103
sources therefore require no adjacency bound on their own payment,
even when there are two deficient olds. Existing optional groups
still meet the table's independence or one-neighbor condition:
their established geometric gates test the relevant possible
positive core-nine sites, not merely the earlier payment list.
In particular, a new positive co-sender adjacent to an older
isolated source and to their common receiver is an ambient neighbor
of the older source that is not an isolated ghost. It lies in
the older source's actual old chart and is subject to that
source's existing potential-competitor count. A saturated old
cannot be a positive core-nine competitor.

In kind 4, use the same four disjoint high/low pairs, each with one
unit of capacity. New d2 BASE uses the low site. A high payment is
only available when the paired low is absent from the actual sender
set or its absence follows from the existing local noncompetition
proof. A new positive sender at that low would already be visible
to that gate, so no additional pair budget is created. Kinds 2, 5
and 6 receive no new BASE payment. Kind 5 special half/fifth
slots are unchanged. Rank-nine one-D receivers are separate.

This proves that inserting these new BASE payments does not overload
the earlier shared policy, under its original hypotheses. It uses the
published mixed atlas checks, not a new statement that each recipient
has strict spare capacity. Other kinds of source and any proof of
strict total deficit still require separate treatment.
