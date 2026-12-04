# Lean pieces for the adaptive-tail proof

Both standalone files replayed in Lean 4.34.1 on their exact recorded byte hashes.

- `GridPhasePhysical.lean` checks the phase/count invariant, proves the bridge to lists of physical slot words, and proves the finite weighted union step and exact arithmetic.
- `Bellman.lean` proves that a fixed product law is pointwise dominated by successive adaptive maxima. It also proves order swaps for commuting state transitions, the weighted push/convolution semantics, and the fixed-order slack arithmetic.

Replay by `lean --stdin < GridPhasePhysical.lean` and `lean --stdin < Bellman.lean`. These proofs use standard axioms only. They do **not** yet formally verify enumeration of the row-law banks, evaluation of the numerical Bellman table, or the preceding atlas. Those exact computations have separate independent C++ replays.
