# Exact five-mark fork semantics and permutation transport

The literal word-membership relation is bound to the rooted color
profile at arbitrary depth. The theorem actual_packed_fork composes the
reference bit mapping, the verified faster word-row XOR-and-tau fork,
and the mathematical recurrence for an arbitrary binary branch.
actual_packed_leaf checks the five exact singleton seeds.

LabelTransport proves arbitrary-labeling equivariance for the abstract
flow and clipped cut optimum. PackedCutTransport proves that the
desired packed cut signature transports a conservative envelope. It
normalizes the last mark by complementing the mask and reflects the
true swap code via membership, not list order. Its input includes
explicit component equalities for the transported code, so it does
not silently assume equivalence of the legacy imperative permSig.

All local proofs are ordinary Lean, with the literal XOR and popcount
audits as assumptions of the optimized fork. This packet does not
bind the raw move table, stored-code getters after permutation, the
full size/period gates, or dictionary coverage into the catalogue
induction. In particular it is not the complete graph proof.

Run bash replay.sh with Lean 4.27.0 and the pinned Mathlib build
directories on LEAN_PATH. The other modules are taken from the
adjacent source packets rather than duplicated.

The added PackedCardinality module verifies the physical cardinality
and dense skip contracts of the reference and fast mapped fork. It
does not claim the legacy imperative size or period certificate.
CheckedRootRecurrence supplies literal membership for the recursively
computed rooted checker and reflects exact glue by word intersection.
PackedLabelTransport proves true bit reindexing realizes the abstract
label permutation (but does not identify the legacy raw move table).

The separate optimized native closure checker from the adjacent
verified-fast-fork packet was replayed on [0, 1024) and [1024, 3796).
Both returned true, covering all rows. OPTIMIZED-REPLAY.log records the
two optimized runs and the matched baseline on the small slices.
That finite replay uses compiled Lean; it is not a new fully
kernel-checked proof of the finite catalogue.
