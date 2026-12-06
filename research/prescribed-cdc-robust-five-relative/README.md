# Every balanced demand on five marks, with no pinned stem

For a robust trivalent tree with five groups of leaves, prescribe
one F₂² value at each group with total zero. There is a nonzero edge
assignment locally balanced at every internal vertex that realizes
these five arbitrary demands. The edge color at the stem is not
specified. At zero demand this recovers the
[ordinary five-circuit theorem](../prescribed-cdc-robust-five/PROOF.md).

[Proof and exact calculation](RELATIVE.md). The complete scan
checks 15,279,935 cut-possible splits after safe density and
richness skips. It finds 673 nonfull fixed-palette sums and
30 nonfull unrestricted-palette hulls; the four-mark merge tests
leave 26. All 26 have rich side size at least 244 and thin side
size at most 8. Rotating around the central vertex preserves
the desired load if the stem is free. Three thin arms would
then have size at most 8, and every opposite fork at most 128.
No obstruction remains. The 673 include relaxations and
are not actual counterexamples with a pinned stem.

This is a terminal-only analogue of group connectivity, with
zero prescribed at every unmarked internal vertex, not a claim
of full group connectivity of the graph. General group
connectivity terminology comes from
[Jaeger, Linial, Payan and Tarsi](https://doi.org/10.1016/0095-8956(92)90016-Q)
and allows arbitrary zero-sum demands at all vertices.
Their two-edge-disjoint-spanning-trees criterion cannot apply:
with I internal vertices and five marks, the quotient has I+5
vertices but only 2I+1 edges, seven fewer than the two required
spanning trees would use. No matching primary theorem was located in the
focused literature search, not a historical priority guarantee.

RelativeBridge.lean kernel-checks invariance of the actual
desired (possibly nonzero) flux under re-rooting and the arbitrary
size theorem conditional on the finite table's coverage.
RelativeRows.lean independently checks the 26 literal
cardinality pairs. The full finite relative census and the
arbitrary-graph frontend are not end-to-end Lean.

From the repo root:
`lake env bash research/prescribed-cdc-robust-five-relative/replay.sh`
