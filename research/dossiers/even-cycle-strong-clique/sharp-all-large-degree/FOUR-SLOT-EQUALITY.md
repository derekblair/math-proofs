# Closing the three-deficit branch without a light-port case split

Let q = 2k−4 be the number of heavy roots. For k ≥ 5 the complement on
these roots has no simple path on five vertices, so its edge count is
at most 3q/2. At equality, the [Lean equality-split lemma](PathFourEquality.lean)
extracts an isolated K4 and propagates equality to what remains.
Repeated splitting shows the complement is a disjoint union of K4s.

The equality structure itself is impossible. Number the K4s from 0 to
r−1, and the vertices in each from 0 to 3. For r ≥ 2, use four consecutive
rows indexed i = 0, 1, 2, 3. Row i starts with the two vertices numbered
2⌊i/2⌋ and 2⌊i/2⌋+1 of part i mod 2, then takes vertex i of each of parts
2 through r−1 in that order. Join the rows cyclically. The resulting
Hamilton order has exactly four consecutive pairs from the same part:
one at the start of each row. Row boundaries always cross parts,
including the last-to-first boundary when r = 2. With weight 2 on each
nonedge and 1 on each ambient edge, the order has weight q+4 = 2k.
Each doubled pair is replaced by a distinct common free neighbor
using the existing heavy-root supply and cycle lift (k ≥ 4).

Thus for k ≥ 5 the complement has at most 3q/2−1 edges. This supplies
the last edge of saving on top of the two from the refined light-pair
budget. For k = 4, the only case needing an extra edge is an empty
ambient graph on four heavy roots. All four pairs of any cyclic
order are then doubled and the same lift gives a C8. The calculation
of the threshold is unchanged. This route does not need a separate
ambient Hamilton path argument or an extra assumption on light contacts.

The recursive counting split passes Lean. The four-row weighted
construction and its final assembly are still paper, with an
explicit finite control over the first 1,024 part counts.
