# [WIP / EXPLORATORY, NOT VERIFIED] Closing k = 3 at Δ = 6..10: feasibility, critique and pushdown design

**Status: draft, no claims.** This is planning material for the C₆-free strong clique bound ω′₂ ≤ 5Δ − 10 at Δ = 6..10. The
ranges already covered elsewhere are Δ = 5 (#152) and Δ ≥ 11 (#204, Lean-verified). Nothing here is a proof. All lemma claims
below are unverified unless an independent review is added later.

## Contents
| File | What it is |
|---|---|
| `FEASIBILITY.md` | Coordinator's note, scaling the Δ = 5 SAT pipeline to Δ = 6 (estimator plus 10 tiny probes) |
| `FEASIBILITY_CRITIQUE.md` | Fresh adversarial critique by a separate session. Verdict: SOUND-WITH-FIXES |
| `PUSHDOWN_DESIGN.md` | Design for pushing the Δ ≥ 11 proof down to Δ = 10, 9, 8 (claimed SAT-free) and Δ = 7 (a small residual SAT search) |
| `PDREV.md` | Fresh adversarial review of the route choice and the pushdown lemmas. Verdict: TIER1-OK-WITH-FIXES |
| `tier1_delta10/` | Δ ≥ 10 paper proof `PROOF_1B_D10.md` (marked READY by its author), Lean plan `PLAN_1B.md`, and a fresh critique `CRITIQUE_1B.md` (READY-AFTER-FIXES; 0 blocking/major on the proof, 2 major plan fixes). The Lean build is in progress; not verified yet |
| `scripts/` | Estimator and probe scripts and outputs; `scripts/d6crit/` holds the critique session's check scripts |

## Corrections to FEASIBILITY.md (from the critique; FEASIBILITY.md is kept unchanged)
1. **The T = 20 SAT control was in the wrong cell.** The hairy K₅'s reduced-witness cell is (15, 7), not (15, 9). The (15, 9) SAT
   model is a different witness.
2. **The (16, 8) count of 3,300 cuts is not comparable to Δ = 5.** It came from the base encoding. With the Δ = 5-style light
   encoding and anchor cuts the critique measured 50–100 cuts.
3. **Leaf CNF growth was understated.** The T2a anchor cuts blow up 6.5–8.9× at large n, so `not2a` is required there.
4. **The 1.9 GB Lean RSS was misattributed.** It is the Lean/Mathlib import baseline, not growth with the number of leaves.
5. **The (e2) lemma and the pushdown outlook need updating.** The critique gives a paper proof of (e2) and an extension to r0 = 9.
   Both are unverified.

## Review status of the pushdown lemmas (PDREV, one independent session; not Lean-checked)
- **Tier 1 (Δ ≥ 10):** P10-A and P10-B were verified line by line and by finite checks. P10-B needs specification fixes.
- **Verified:** P9-A, P9-B and P9-D, and P8-B, P8-C and P8-D. The P8 lemmas were verified computationally; algebraic proofs are
  still needed.
- **Proof sketches wrong, statements believed true and fixable:** P9-C and P8-A.

## Current plan (route chosen by the coordinator, order refined by PDREV)
1. Tier 1, Δ ≥ 10: a paper proof (`PROOF_1B_D10`) and a Lean plan (in progress), then critique, Lean build, independent verify
   and a separate PR.
2. Merged Tiers 2+3, Δ ≥ 8, after fixing P9-C and P8-A. The |U| = 5 case is pushed to Δ ≥ 6 in the same module. Tier 2 is skipped
   as a separate target because Tier 3 subsumes it.
3. In the first window with enough free memory: the Δ = 7 residual SAT pilot (6 leaves) and a small Δ = 6 canary comparing the
   two candidate encodings.
4. Then Δ = 7, then Δ = 6.

Absolute `/workspace/...` and `/tmp/...` paths in the documents refer to our working tree.
