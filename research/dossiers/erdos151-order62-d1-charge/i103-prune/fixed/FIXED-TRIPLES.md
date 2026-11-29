# Exact triple projection excludes the I103 no-BASE residual on charts 11, 16 and 38

Continue the [blocker-capacity sieve](../I103-BLOCKERS.md) for the three
one-unmarked ghost patterns 41, 47, 52 with P22, I103, no Cp, and no
ghost–ghost D edge. On **charts 11, 16 and 38**, an actual host in this branch
must have a pre-existing BASE type at a saturated old. This is not a
charge-capacity proof for competing senders and not order-62 closure.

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

Charts 11, 16 and 38 have 2,424, 864 and 6,144 exact contradictions, across
the three support IDs. Pass chart no-BASE rows from the projector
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
prior census are reused. The graph-level proof and certificate
replay are not end-to-end Lean. The BASE-type charge capacity,
I104 placements and all other order-62 branches remain open here.
