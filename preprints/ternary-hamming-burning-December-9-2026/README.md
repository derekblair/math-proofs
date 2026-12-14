# [Burning Numbers of the Ternary Hamming Graphs H(n,3) for n = 12, 15, 18, 20, 21, 22, 23, 24, 25, 28 and Cases of Tokushige's Simultaneous-Band Problem](paper.pdf)

Derek Blair · December 9, 2026 edition (updated December 13, 2026 for tranche 5)

The committed [PDF](paper.pdf) (29 pages, sha256 `5d4003261d8b37d8e15f350b90deaefab28650424a49a1f29d3439169a690cf8`) is freshly compiled from [paper.tex](paper.tex) with zero warnings, zero overfull boxes, and 100% embedded Type 1 fonts, and reports the tranche-5 Lean results (unconditional `Statement 7`, `Statement 8`, `Statement 9`, `ProblemCases789`, `b(H(22,3)) = 16`, `b(H(28,3)) = 20`, and all eight PR #296 burning numbers).

## Lean formalization

All 410 ternary/Hamming modules in [`lean/Mathproofs/Combinatorics/`](../../lean/Mathproofs/Combinatorics/) compile with Lean 4.35.0. The merge build reported 68 warnings in 13 earlier modules. The 134 modules added or extended in tranche 5 compiled without warnings under `lean --trust=0` and passed `leanchecker`. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

- All eight PR #296 headline burning numbers plus `n = 22` and `n = 28`: `b(H(n,3)) = 10, 12, 14, 15, 16, 16, 17, 18, 18, 20` for `n = 12, 15, 18, 20, 21, 22, 23, 24, 25, 28` (`TokushigeProblem.sixBurningNumbers`, `TokushigeProblem.burningNumber_22`, `TokushigeProblem.burningNumber_28`, `TernaryCover.ternaryHamming12_burningNumber_ten`, `TernaryCover.ternaryHamming25_burningNumber_eighteen`), plus `b(H(n,3)) = 4, 6, 8, 10, 12` for `n = 4, 7, 10, 13, 16` from `k ≤ 5`.
- Tokushige's Problem 12 **unconditionally** for `k ≤ 5` (`TokushigeProblem.statement_le5`) and for **all three PR #296 headline cases `k = 7, 8, 9`** (`TokushigeProblem.problemCases789_proved : ProblemCases789`):
  - **`k = 7` (`n = 22`)**: `Tokushige7.statement7` (discharging all 2,444 residual profiles of `Residual7` via 32 kernel-verified hybrid two-colour joint shape certificates) and `TokushigeProblem.burningNumber_22` (`b(H(22,3)) = 16`).
  - **`k = 8` (`n = 25`)**: `Tokushige8.statement8` and `Tokushige8.remaining8_proved` (certifying all 917 good shapes via `k`-parametric 1D/2D DAG envelopes and branch-and-bound, the zero-walk partition bypass over all 1,291 partitions, all 374 bad shapes covering 154,190 `CanonMax` profiles, and the unique split-block residual profile `[5,4,4,2,2,2,2,2,2]`).
  - **`k = 9` (`n = 28`)**: `Tokushige9.statement9`, `Tokushige9.remaining9_proved`, and `TokushigeProblem.burningNumber_28` (`b(H(28,3)) = 20`) (certifying all 1,463 good shapes via `k`-parametric 1D/2D DAG envelopes, tail-passing polynomial-slice branch-and-bound `bnbSliceTail` with 3,194 named bank constants, the `O(N log N)` partition bypass over all 2,194 partitions, all 731 bad shapes covering 420,206 `CanonMax` profiles, and all 9 split-block residual profiles).
- Independent computational prior art for `k = 6`: A. Mellino, *Tokushige's Problem 12 at k = 6: an exact computational proof*, arXiv:2611.01429v1 (`https://hexagonmath.org/2611.01429v1`, does not cover `k = 7..11`). No priority is claimed.

[The verification record](../../VERIFY-296.md) includes the original proof checks in §16 and Appendix G. Section 17 verifies the corrected parameters in Table 6, the base-16 shape keys and the sizes of the walk groups.

## Rebuilding the PDF

Run these commands in the preprint directory with `pdflatex`. Section 17 of the verification record gives the TeX environment and timestamp used for the committed PDF.

```sh
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex || exit 1
done
```
