# K4D12 build report (native, Neon review pending)

Built natively by the coordinating session on 2026-11-30, ~18:05–18:50 PST. Every Lean start waited for
`sched/memacct.py` effective_free ≥ 0 and went through `run_low_lean_candidate_v3.sh 600` (`tools/compile_k4d12.py`).
Lean v4.33.1, Mathlib `lean/MATHLIB-REVISION.txt`. Upstream (#237 K4D13, #226 KGLow/KGen) oleans used read-only.

| module | lines | peak VmHWM (MiB, replay) | content / origin |
|---|---:|---:|---|
| L7Base | 72 | 690.4 | path/miss6 helpers for Lemma 7A (new) |
| L7P6_00..07, L7P6 | 2,038 | ≤ 752.1 | Lemma 7A (P6) on `Fin 7`, generated (`tools/gen_l7.py p6 … 150`), 875 leaves |
| L7AH_00..07, L7AH | 2,596 | ≤ 789.6 | Lemma 7A (AH) on `Fin 7`, generated (`tools/gen_l7.py ah … 150`), 983 leaves |
| L7Gen | 213 | 711.2 | transport to any 7-vertex type; pendant split; cover lemma (new) |
| Cell43 | 443 | 825.1 | Prop. 3.1, `cell43_bound` (new) |
| Ex9_27 | 267 | 810.1 | Lemma 2.1, C₈-free on ≤ 9 vertices ⇒ ≤ 27 edges (new, via #226's Dirac) |
| Wall1_D12 | 301 | 833.8 | h₁₂ table, T ≥ 4 and T = 3 cells; adapted copy of #237 `Wall1_D13` (`tools/mk_wall1.py`) |
| Star5Base, Star5_A, Star5_B, Star5 | 645 | ≤ 890.9 | Lemma 4.1, generated (`tools/gen_star5.py` + `tools/split_star5.py`), 174 leaves |
| W2aCyc | 281 | 808.8 | the W2-a C₈ (`pick4` tree from `tools/gen_pick4.py`, 111 leaves) |
| Arith_D12 | 45 | 723.2 | Wall-2 arithmetic at Δ = 12 (new) |
| W2Special | 240 | 849.4 | W2-a and W2-b refutations (new) |
| Wall2_Case2L_D12, Wall2_Case2_D12, Wall2_D12 | 366 | ≤ 913.8 (PassMax; VmHWM 911.2) | Wall 2 at Δ = 12; adapted copy of #237 `Wall2_Case2_D13`/`Wall2_D13` |
| Main | 81 | 822.0 | headline + variants; Δ ≥ 13 delegates to #237 |
| Sanity_D12 | 54 | 821.3 | sharpness, 63-edge boundary, `Fin 0`; adapted copy of #237 `Sanity_HairyK` |

Splits for memory: Star5 (unsplit 957.6 MiB → 890.9 / 856.8), Wall2_D12 (unsplit 978.7 MiB → 865.0 / 913.8 / 840.9 (PassMax)).

Reproducibility fixes made before V1: modules whose `.olean` stored linter warnings embedded the absolute source path, so
`tools/gen_l7.py` emits `set_option linter.unusedVariables false` and `Cell43` sets `linter.unusedTactic`/
`linter.unreachableTactic false`. These options only silence linters. The generators reproduce the committed files
byte-for-byte (`gen_l7.py` with maxleaves 150; `split_star5.py`).
