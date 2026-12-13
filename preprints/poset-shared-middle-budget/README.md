# A Shared Middle-Anchor Budget for Linear Extensions of Posets of Bounded Range, with a Lean Formalization

Derek Blair · December 13, 2026 edition (PR #318, Tranche 16)

> **Historical PDF notice:** The committed [PDF](paper.pdf) (46 pages, SHA-256 `9a04ff1a078e6081deeef592e9daf61c72d58c513556a39e03af3827586f7855`) is the historical December 12, 2026 tranche-15 Tectonic build predating the unconditional discharge of `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` and `Headline`. The updated [LaTeX source](paper.tex) governs pending PDF regeneration on a TeX-equipped host: `dominic` has only bare `texlive-base`/`texlive-binaries` (`pdftex`/`xetex`/`luatex` plain TeX) without `pdflatex`, `latex.ltx`, `article.cls`, `tectonic`, or a TeX Docker image, and standing fleet rules prohibit unauthorized fresh software installs.

## Summary

We prove unconditionally in Lean 4 (with Mathlib, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`) that for every `D ≥ 4` and every finite non-chain poset `P` of range at most `D`, the balance constant satisfies `δ(P) > (5 − √5)/10 + 1/(12 F(D))` (`PosetSharedMiddle.headline : Headline` in [Main.lean](../../lean/MathProofs/PosetSharedMiddle/Main.lean)). The formalization spans 71 Lean modules (fresh-built with `-DwarningAsError=true` and independently replayed by `leanchecker`), including the full Chan–Pak combinatorial-atlas proof of the Alexandrov–Fenchel inequality for simple strongly isomorphic polytopes and a generic H-representation simple-refinement and simultaneous Minkowski-smoothing proof for general strongly isomorphic polytopes.

Scope and proof map: [lean/docs/poset-shared-middle-budget.md](../../lean/docs/poset-shared-middle-budget.md) · Verification ledger: [VERIFY-318.md](../../VERIFY-318.md).

## Rebuilding the PDF

On a host with Tectonic 0.17.0 and its offline bundle cache (as used in Tranches I–XV):

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```
