# DRAFT / work in progress: corrected proof of Lemma 4.3 of Cho–Choi–Kim–Park (strong cliques in C₂ₖ-free graphs)

**Status: paper proof only. NOT formally verified; no claim.** The v1 write-up got one fresh adversarial review: PASS-WITH-CHANGES, 0 blocking, 0 major, 6 minor findings. v2 applies those six fixes. A second fresh, blind adversarial review of v2 (`proof/CORRECTED_PROOF_v2_REVIEW.md`) returned **PASS**: 0 blocking, 0 major, 4 cosmetic minor findings, with M1–M6 confirmed fixed. Two independent paper reviews are still not a formal verification. The Lean formalisation planned in `proof/PLAN.md` has not been built yet. This draft PR is here so the work is not left stranded; it is not ready to merge.

## What it is

Lemma 4.3 of E.-K. Cho, I. Choi, R. Kim, B. Park, *The strong clique number of graphs with forbidden cycles* (arXiv:2003.10139v1) says, roughly, that a matching of size 2k inside a strong clique forces a C₂ₖ. That lemma is the key step in their large-Δ bound for C₂ₖ-free graphs. Our audits (`audit/D2_AUDIT.md`, `audit/D2B_AUDIT.md`) found three local defects in the preprint's proof:

* **L1:** the transversal must exclude x′.
* **L2:** a fixed per-vertex choice W(v) fails. A 12-vertex example breaks the literal step at k = 3 and lifts to k ≥ 4.
* **L3:** a size typo (|M′| = 2k − 3).

We also give a counterexample showing that the statement fails at k = 2. None of this amounts to evidence that the lemma is false for k ≥ 3.

`proof/CORRECTED_PROOF_v2.md` is a self-contained proof that repairs these defects. It proves the positive form: for k ≥ 3, a matching of size 2k that is a strong clique forces a C₂ₖ. The proof has 15 steps and maps each step to a planned Lean lemma.

## Contents

| Path | Content |
|---|---|
| `proof/CORRECTED_PROOF_v2.md` | current write-up (v2) |
| `proof/CORRECTED_PROOF.md`, `proof/CORRECTED_PROOF_REVIEW.md` | v1 and its adversarial review |
| `proof/CORRECTED_PROOF_v2_REVIEW.md` | blind adversarial review of v2 (PASS) |
| `proof/PLAN.md` | Lean formalisation plan (not built) |
| `audit/` | defect audits of the preprint and a prior-work survey |
| `large-delta/LARGE_DELTA_OUTLINE.md` | proof outline (planning document, NOT verified, no claim) for the large-Δ theorem built on Lemma 4.3: the CCKP route at Δ ≥ 11 for k = 3, candidate improvements (Δ₀(3) = 9; a quadratic Δ₀(k)), a Lean lemma table, and ranked bolder targets. Its independent critique `large-delta/LARGE_DELTA_OUTLINE_CRITIQUE.md` returned NEEDS-CHANGES: 0 blocking and 6 major findings; it found the core route sound. |
| `large-delta/LARGE_DELTA_OUTLINE_v2.md` | outline v2. It applies all 12 critique findings and none are disputed. Still a planning document; Its independent check `large-delta/LARGE_DELTA_OUTLINE_v2_CHECK.md` returned NEEDS-CHANGES: 0 blocking, 1 major, 4 minor. The core steps and constants were re-verified; the major finding is that the long-range "north star" boundaries stated for the side families are too strong. |
| `candidates/F_k/` | candidate family (from the critique) with Δ = 2k−2, no cycle of length ≥ 2k, and a strong clique of 2k²−2k−1 edges, k−2 above the conjectured bound. Supported so far by a hand proof and a Python brute-force check for k = 3..6; not yet formalised. |
| `lean-wip/` | Lean build in progress (following `proof/PLAN.md`). `Defs` and `Special` compile with standard axioms; `PathLemma` is written but not compiled; the remaining modules have not been written. Paused when the box's memory gate closed (`lean-wip/BUILD_REPORT.md`). Not verified. |
| `computations/` | small heuristic searches: adversarial instances against individual proof steps, and a k = 3, Δ = 6..14 search whose best found value is 5Δ − 10 (no counterexample to the 5Δ − 10 bound found). Supporting evidence only, not proofs. |

Line references to the preprint are to its arXiv TeX source, which is not included here. Absolute `/workspace/...` paths in the documents refer to our working tree.

## Next steps

1. ~~A fresh review of v2~~ (done: PASS).
2. The Lean build (started) following `PLAN.md`, with an independent verification.
3. The large-Δ theorem built on it, which is not attempted here.

We have not contacted the authors. The journal version of the paper was not consulted, so it may already contain fixes.
