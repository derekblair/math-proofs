# Exact three-orbit phase masks under the radius-eleven pair cap

For either of the gain-three and gain-five 238-vertex starters, the
published robust thirteen-orbit theorem gives at least four lost edges
outside any selected pair of invariant reference orbits. A candidate
at distance at most eleven therefore has pair loss at most seven.
The existing four-touched-orbit consequence then forbids a fully
deleted reference orbit. For any triple the sum of its three local
losses is at most ten, by summing its three pair inequalities.

This packet turns *arbitrary* sets of relative phase rows, not just
complete affine lines, into exclusion clauses on triples. A normalized
phase row (0,x,y) carries a target cycle with exactly the three
listed matching edges at those indices. Its seven deck translates
supply cycles at all indices (t,t+x,t+y). For deletions A,B,C (each
a subset of [0,6]), the row forces C to contain the translate by y
of the complement of A union (B-x). Hence a putative cover must
satisfy the respective width restrictions
A.size,B.size,C.size <= 6, pair sums <= 7, and total <= 10, as well
as this incidence test for every supplied row. A manifest of literal
cycles suffices to check all assertions. Additional orbits in the
reference, or the eventual replacement edges, do not invalidate any
literal witness already contained in its protected graph plus triple.

The native generator fixes A up to deck rotation and scans all B;
its minimum admissible C is the union of the forced sets. The Python
replay does not use that symmetry or the generator's choice of minimum
C. It builds a single packed universe of **all** width-admissible
three-mask triples, and intersects it with the truth set of each row
until no cover remains. Each literal cycle is independently tested
on the protected labeled 238-vertex graph. Every edge on the cycle
must be either protected or exactly one of the three normalized
orbit edges; deck translates are valid because every edge list and
the protected graph were defined by their seven translates.

The same supplied census of 105,950 compatible tuple candidates was
tested independently in the two gains. In gain five, 14,207 distinct
hard supports were verified; in gain three, 19,262. These are not
claims of an exhaustive census over every triple or a radius-eleven
matching exclusion. The results exclude references containing one of
the checked triples, subject to the already proved pair-budget and
four-touched necessary conditions. No Lean or full conjecture claim.

## Replay

Run `bash replay_three_pair_cap.sh` alongside `shape_replay.py`. The
independent replay checks exactly 116,802 normalized literal witnesses
for gain three and 85,650 for gain five in the compact packets. Each
certificate was greedily reduced to 5–8 genuinely needed phase rows.
To repeat discovery and row reduction too, pass `--full`; the script
uses the frozen candidate census, whose arbitrary selection does not
affect the validity of any certified clause.
