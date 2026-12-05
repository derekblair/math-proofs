# Simultaneous blocker capacity in the I103 / P22 multi-loss branch

This is an order-62 Erdős #151 pruning rule, not a discharge or graph
classification. Use the isolated 14/14 one-unmarked-ghost frame of
[the multi-loss reduction](../multi-loss/PROOF.md), and its three
surviving P22 supports 41, 47, 52. There is no Cp or ghost–ghost D edge
in these supports. Assume total exterior occupancy I=103. The 49
exterior vertices are 11 singletons, 22 true D pairs, and 16 larger
columns. Since 11+44+3·16=103, every larger column is an exact triple.
Relative to stock 104 there is exactly one degree-11 owner v; all
others have ambient degree twelve. A saturated old has known lone
stock four (its A singleton and three incident true D columns),
hence degree twelve and marked core degree eight. It cannot be v.

## Clean extension and actual blocking edges

Say x is separated from a saturated old u if x≠u, the two are
nonadjacent among the twelve owners, have no common owner neighbor
there, and there is no physical two-owner column on {u,x}.
Here the last check is just the D-pair check because Cp is absent.
Absence of a true D pair alone is not sufficient when Cp is allowed.

The set N(x) is clean. Adding u can only create a triangle involving
two shared large exterior columns. In fact the common source w is
nonlone-adjacent to u and has no edge to an exterior vertex. The
separation check excludes all common owner neighbors, and the singleton
and two-owner restrictions exclude the other small exterior vertices
of N(x) from u's neighborhood. All large incidences at u are core,
and in particular nonlone. Thus N(x)∪{u} is clean exactly when
there is no **edge** between two large exterior columns incident to
both u and x. In particular, for each separated full degree-twelve
owner x a blocking edge is required by the no-clean-13 hypothesis.

At saturated u root its marked eight-link at the common source w.
Its neighbors in that link correspond to u's old chart neighbors.
The far vertices are all the large columns at u. A far vertex with
mask size a already spends a of its two other owner incidences on
chart neighbors of u. Each distinct separated owner can consume one
of the remaining (at most 2−a) incidences. Choose one actual blocking
edge for each separated full owner. In the far-link graph these edges
are a multiset of edges with vertex capacities max(0,2−a), since
an owner label occurs at most once among the chosen edges. A repeated
edge for two different owners uses two units at both endpoints.
This proves a necessary b-matching bound without claiming that every
capacity-feasible multiset has a graph realization.

## Exact atlas and debt-owner rule

The seven rooted marked-eight tables give these capacity distributions:

| Root degree | Exact capacity counts | Maximum |
|---|---|---:|
| 2 | 2 of capacity 1, 14 of capacity 2, 6 of capacity 3 | 3 |
| 3 | 8 of capacity 0, 16 of capacity 1, 4 of capacity 2 | 2 |
| 4 | 6 of capacity 0 | 0 |

No other root degree occurs. At degree three the four capacity-two
roots are exactly kind 3, positions 4–7. Those give an existing BASE
type (kind 3, degree 3), not a new receiving slot. Hence without a
BASE root the conservative maxima at degrees 2,3,4 are respectively
3,1,0. The calculation makes no assumption about the other BASE types.

For each saturated old u let f(u) count full owners separated from u.
If f(u) exceeds the unrestricted maximum the placement is impossible.
If it exceeds the no-BASE maximum but does not exceed the unrestricted
maximum the placement forces a BASE root. Otherwise, when v is
separated from u and f(u) equals the no-BASE maximum, v cannot have
a blocking edge at u without exceeding that maximum, by the same
multiset argument using the full owners and also v. Thus u is safe
to add to N(v) under the no-BASE assumption. Two nonadjacent safe olds
extend the clean eleven-set to a clean thirteen-set. Each individually
creates no lone edge or triangle, and their nonadjacency excludes any
triangle using both.

## Reproducible placement census

Run `python replay.py` here in the dossier. It uses the repository's
existing local-data atlas/charts and checks the pinned multi-loss
archive hash before reading the three surviving support patterns.
Requires Python 3 and a C++17 compiler. It enumerates all 9! labeled
old-owner placements for each of twelve admitted source charts and
each support; the three ghost identities remain as specified by each
pattern. Discard any placement where a true D pair is a chart edge
(then the D column's two incidences could not be lone). For each
placement try each nonsaturated old and each ghost as the unique
degree-eleven owner. Counts are labeled placements, not isomorphism
types or host graphs.

| Support | Tested | Impossible atlas capacity | Forces BASE | Further no-BASE debt cut | Residual |
|---|---:|---:|---:|---:|---:|
| 41 | 4,805,280 | 3,520,456 | 909,336 | 19,440 | 356,048 |
| 47 | 4,805,280 | 3,520,456 | 909,336 | 19,440 | 356,048 |
| 52 | 4,805,280 | 3,520,456 | 909,336 | 19,440 | 356,048 |

The categories are disjoint in the listed order. The atlas is also
cross-checked against the [pinned Lean table](https://github.com/derekblair/math-proofs/blob/745479ff52075f225e3c7dc91cc0f76ce7830115/research/dossiers/erdos151-k4free-h13/MarkedLinkTable.lean).
The graph-to-capacity implication and census are not formalized in Lean.
Forcing a BASE type here does not assert that competing senders can be
paid in this branch. No entire support pattern is eliminated, and no
I104 or order-62 closure is claimed.
