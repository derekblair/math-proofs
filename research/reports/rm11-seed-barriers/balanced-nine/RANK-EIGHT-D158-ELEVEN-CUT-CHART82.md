# Chart 82 k11 exact exclusion

For Walsh weight 91, all eight right-three-plane residues completed
with 536,719,736,685 nominal ordered pairs, no physical mean calls and
zero survivors. All provenance, block and independent quota audits
passed. Chart 21 orbit-mask residues 17 and 18 also passed their
separate audits (989,441 calls in total, zero survivors); that chart is
not yet excluded. The ledger now has 121 of 167 exact external
exclusions in this branch. These are not Lean certificates.

Replay: `bash run-sharded-durable.sh 82 11 91 8 m31-right-three-planes`.

## Joint mixed-cubic test

The earlier congruence-only pre-screen is now coupled to both exact
second moments. An emitted correction of size k with q points off the
chart support obeys sum T^2 = 128k and sum A*T = 128(k-q), since every
on-support correction has its chart sign. Track both totals and the
mixed-cubic residue for each compatible scalar assignment. This dynamic
program completed on all 13 chart/count pairs from charts 82 to 90.
All passed. The relaxation is not a pruning rule in the production
search and its passing candidates need not correspond to actual corrections.
