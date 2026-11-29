# Exact optimum 1,371 for the prescribed eight-leaf star in Q9

This is an explicit signing with **1,371 positive edges**. Every square in
two leaf directions has odd positive-edge parity; every square in the
center direction and a leaf direction has even positive-edge parity.
No square has all four edges positive. The signing has 19 positive
center edges, divided 9/10 by leaf parity, and no nonidentity leaf
translation preserves it.

The [companion upper-bound proof](../README.md) excluded 1,372 and
therefore gives the exact maximum 1,371 for this model. The new witness
closes the previous 1,370–1,371 interval; neither it nor the companion
bound resolves [the unrestricted Erdős problem #86](https://www.erdosproblems.com/forum/thread/86)
or claims a new unrestricted subgraph record. The upper-bound dossier is
computer-assisted and not entirely formalized in Lean.

## Verification

- `python3 -I -B verify_1371.py StarNineWitness1371.lean` reconstructs
  the 2,304 undirected cube edges from the 256 ternary spins, checks all
  4,608 squares directly, counts the positive edges, tests every leaf
  translation, and exactly compares all nine rows with the Lean data.
  The verifier needs no solver or code catalogue. Zero spins indicate
  positive center edges; their otherwise unused gauge signs are fixed
  to −1.
- `lake env lean StarNineWitness1371.lean` from the pinned Mathlib
  environment (or use Lean with that environment's search path) checks
  the nine bitset rows by ordinary kernel reduction, including face
  parities, square-freeness, count 1,371 and trivial leaf periods. Use
  Lean 4.27.0 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.

The search kept the tetrahedral distance-two pattern on one shore of
19 candidate center positions, then found a switching solution on a
fixed support. No assertion of complete tetrahedral classification is
needed for a lower witness.
