# Verification receipt — 2026-12-23

- Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Exact Lean source SHA-256: `562aeb766d65ee9ed4adcb11315f6db504ca66c1c6a3c7a57b85ffc448891ea6`.
- PDF SHA-256: `d8c765043a27339c9950186c1b4705ff084dc3d3149135ea95970e04defc9e9e`.
- Exact full source replay on the pinned local cache on 23 December 2026 exited 0, with trust level 0 and warnings as errors. No sorry, admit, custom axioms or native_decide.
- Replay from the repository's `lean/` directory with the pinned dependencies already built:

```sh
LEAN_PATH="$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)" \
  lean +leanprover/lean4:v4.35.0 -t 0 -M 24576 -j1 -T 0 -DwarningAsError=true --stdin < Mathproofs/Combinatorics/BipartiteWeakSaturation.lean
```

All 16 explicit axiom audits print only standard Lean axioms (propext, Classical.choice, Quot.sound): moment_independent_fin, moment_independent_card, moment_relation_all_nonzero, anchor_feature, full_edge_span, cut_coefficients, cutEdge_injective, cut_vector_relation, force_cut, weakReach_span, weak_saturation_lower_bound, explicit_impossible, wsat_attained_copyFree, wsat_lower_bound, theorem13_upper_false, conjecture61_false.

The general lower bound, the concrete contradiction 91 > 89, and the negation of the asymptotic assertion are included in the same verified file.

The original primary source is arXiv:2508.19435v1, Theorem 1.3(2) and Conjecture 6.1. The statement and parameters were checked against that version. See the manuscript for the dated limited literature audit and related results. No priority claim is made.

AI-assisted research and proof development: OpenAI assistant (Peter), with internal computational checks and input from a separate AI research pass. Exact model version not independently available. A separate AI pass checked construction/finite arithmetic; independent whole-file Lean replay on another machine, human mathematical review and GitHub CI have not yet been verified. This is a public draft for scrutiny, not a peer-reviewed paper. Repository Apache-2.0 license applies.
