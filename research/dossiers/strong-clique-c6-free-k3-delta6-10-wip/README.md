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

## Current plan
1. Pushdown route first. Tier 1 (Δ ≥ 10, lemmas P10-A and P10-B) is under adversarial review now (PDREV).
2. If it passes: a paper proof, then Lean, then an independent verify, as for #204.
3. Then Tiers 2–3 (Δ ≥ 9, Δ ≥ 8), then the Δ = 7 residual SAT pilot.
4. The Δ = 6 SAT pilots are deferred; they need the proof checker and more free memory than the box has now.

Absolute `/workspace/...` and `/tmp/...` paths in the documents refer to our working tree.
