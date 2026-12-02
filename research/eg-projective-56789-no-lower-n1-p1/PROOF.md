# A marked nonagon cannot meet a marked pentagon

In the unrestricted projective max-nine setting (simple connected
polyhedrally and cellularly embedded cubic core, arbitrary partial
triangle truncation, no resulting 8-, 16-, 32-cycle), a nonagon with
exactly one marked vertex cannot be adjacent to a pentagon with
exactly one marked vertex. This is a local reduction, not an
elimination of all lower nonagons, all max-nine, or the conjecture.

Use the unconditional mark palette and the smaller-neighbor
homogeneity from archive
`183410037c57d6602f1d7d0c9a1e23e948bab7499a9117d3c913dd6b9527c69e`.
Here P/H/B/O/N are face sizes five through nine, the suffix is the
mark count. A low-smaller N1 has only singleton smaller runs by the
quota-independent proof in that packet. If N1 meets P1, its edge
to P1 shares their sole mark by the pair palette. At the marked
endpoint the third face E must O2 or N1: it must carry this mark
and be compatible with both P1 and N1. At the ordinary endpoint
the third U is larger by the singleton-smaller result; it must be
O1 or N0. O2 or N1 would also need a mark on its P1 contact, whose
sole other endpoint is already the N1/P1/E actual marked corner;
the new U is distinct from E. All other larger labels have already
been excluded by the pair palette. E/U are distinct and may share
an optional edge or not. The primal selected diamond on N1,P1,E,U
has two known actual facial dual triangles along N1–P1.

Rather than extend the nine-link, finish the **five-link at P1**.
The first additional face V is the other flank of P1–E. This corner
is ordinary because the marked P1 corner is already used. A P1
neighbor across an ordinary edge is among P0/P1/H0/B0/O1/N0.
If E=O2, the allowance is P0/P1/O1/N0: E cannot meet H0/B0,
and a distinct P1 is allowed to share E's *other* mark on its
E-edge, away from the selected original P1. If E=N1, the
allowance is P0/H0/O1/N0: E cannot meet B0, and its only marked
corner was already selected with the original P1. Thus it cannot
share it with a distinct new P1. The final fifth distinct neighbor
W of original P1 is on an ordinary edge, so can be any of
P0/P1/H0/B0/O1/N0. Its contact with U is ensured by requiring
the known far vertex of the P1–U edge to belong to W. At a cubic
vertex this means it shares the required edge with U and completes
the actual corner.

Replay all disk and Möbius cap incidence models of the base diamond
or K4 with the two required filled facets (the pinned four-face
cap generator `diamond_regions.py`); choose each additional genuine
filled triangle, every valid positive gap length, and every exact
mask compatible with the palette. Then attach V and W at their known
real corners. Any further contact to an old face is uniquely a shared
edge or none, since the core is cubic and polyhedral; all available
edge choices, cyclic orders, orientations, gap decompositions and
compatible marks are included. Already occupied corner apertures
cannot support a distinct next face. Core simple cycles through
length32 are examined for whether their lift interval contains a target.
The first appended-face ledger is 6,106 tested, 76 surviving; second
is 558 tested and zero surviving. No future unselected face constraint
is used. The exact code is Python and not Lean.
