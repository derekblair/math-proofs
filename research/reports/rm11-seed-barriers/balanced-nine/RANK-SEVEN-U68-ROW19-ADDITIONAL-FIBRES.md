# Row 19: quotient sizes 9, 18 and 19 are excluded

All 197 indexed profiles at these three sizes are excluded. The affine
bound rejects 21. Exact computation at the other 176 profiles produced
204,830,720 phase trials, 1,496,210 compatible projected signings, and no
physical support passing the combined Walsh cuts. Together with the
earlier outer sizes, only quotient sizes 10 through 17 remain on row 19.
This is not an end-to-end Lean proof.

The relabeling guard retains the lexicographically first topology under
permutations of channels with identical target, weight and defect.
Every such target-preserving relabeling remains available at physical
lift, so canonicalization cannot drop a physical solution. A second
variant caches exact fourth-channel extensions by normalized core
phase. The signs outside the core are generated in Gray order with
two bit masks representing the nonzero ternary values. The cached
value and the uncached path enumerate identical extensions.

`bash replay-rank7-row19-side.sh ledger` regenerates the entire index.
`verify` also reruns the topology and phase-cache entries; `full` reruns
all 176 exact solver entries. The audit includes 25 topology
differentials and a scalar check of every Gray state in 5,000 fixtures.
