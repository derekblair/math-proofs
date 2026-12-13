# [Burning Numbers of the Ternary Hamming Graphs H(n,3) for n = 12, 15, 18, 20, 21, 22, 23, 24, 25 and Cases of Tokushige's Simultaneous-Band Problem](paper.pdf)

Derek Blair · December 9, 2026 edition (source updated December 13, 2026 for tranche 4)

> **Historical PDF notice:** The committed [PDF](paper.pdf) (23 pages, sha256 `aeb08c57f686d580060295b80df451cfc04b3baf0aaa58f77a29a6c0a7ae147c`) is the December 10, 2026 tranche-3r build predating the December 13, 2026 tranche-4 additions (unconditional `Statement 7` and `b(H(22,3)) = 16`, plus 1D envelope shape reductions for `Statement 8` and `Statement 9`). The updated [LaTeX source](paper.tex) governs pending PDF regeneration on a TeX-equipped machine. No LaTeX engine (`pdflatex`/`tectonic`/`latex.ltx`) was installed on the tranche-4 build host (`dominic`), so no regenerated PDF build is claimed for the updated source.

## Lean formalization

All 278 Lean modules under [`lean/Mathproofs/Combinatorics/`](../../lean/Mathproofs/Combinatorics/) compile under Lean 4.35.0 (`lean --trust=0`), pass `leanchecker`, and depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`:

- All eight PR #296 headline burning numbers plus `n = 22`: `b(H(n,3)) = 10, 12, 14, 15, 16, 16, 17, 18, 18` for `n = 12, 15, 18, 20, 21, 22, 23, 24, 25` (`TokushigeProblem.sixBurningNumbers`, `TokushigeProblem.burningNumber_22`, `TernaryCover.ternaryHamming12_burningNumber_ten`, `TernaryCover.ternaryHamming25_burningNumber_eighteen`).
- Tokushige's Problem 12 unconditionally for `k ≤ 5` (`TokushigeProblem.statement_le5`) and **`k = 7`** (`Tokushige7.statement7`, discharging all 2,444 residual profiles of `Residual7` via 32 kernel-verified hybrid joint shape certificates).
- Tokushige's Problem 12 for `k = 8` on 180 accepted 1D envelope shapes (`Tokushige8.statement8_accepted`, `statement8_blocks`, `statement8_iff_remaining : Statement 8 ↔ Remaining8`; 450,288 / 13,884,156 raw profiles) and for `k = 9` on 136 accepted 1D envelope shapes (`Tokushige9.statement9_accepted`, `statement9_blocks`, `statement9_iff_remaining : Statement 9 ↔ Remaining9`; 253,638 / 30,260,340 raw profiles). Full `Statement 8` (`Remaining8`) and `Statement 9` (`Remaining9`) remain open.
- Independent computational prior art for `k = 6`: A. Mellino, *Tokushige's Problem 12 at k = 6: an exact computational proof*, arXiv:2611.01429v1 (`https://hexagonmath.org/2611.01429v1`, does not cover `k = 7..11`). No priority is claimed.

Verification record: [`VERIFY-296.md`](../../VERIFY-296.md) (§15 and Appendix F).

## Rebuilding the PDF

On a host with `pdflatex` (standard TeX Live `latex-base` + `amsmath`/`amssymb`/`amsthm`/`booktabs`/`hyperref`/`lmodern`) or `tectonic`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
