# A single numerical strip transfer, checked in Lean

This pilot checks the jump-nine short strip with pending masks 220 and 830 and 12 active ports, plus five literal replacements with 99 columns. It does not check the entire signature census, construct the graph-to-matching bridge, or prove the all-orders graph theorem in Lean.

- `row_valid` kernel-checks that the displayed short and long port matchings are genuine fixed-point-free involutions and that the five projected rows XOR to the short row.
- `literal_strips` kernel-checks the short and long words against literal adjacency. The executable check requires degree two at every interior vertex, the exact active ports as leaves, the stated port pairing, and full disjoint interior coverage by the walks.
- `sample_connected_replacement` proves that for every valid semantic exterior connected to the short pairing, at least one of the five long pairings is connected to the same exterior. This uses the generic `rawChecks_select` and the matching factorization. It is not yet a theorem identifying the literal walk checker with a Hamilton path in the full graph.

Replay from this directory with Lean 4.34.1:

```sh
(cat MatchingBasis.lean; printf '\n'; cat NumericalStripPilot.lean.inc) | lean --stdin
```

The terminal replay exited 0. The three printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`. The proof uses `decide +kernel` for the literal computations.
