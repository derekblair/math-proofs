# A Shared Middle-Anchor Budget for Linear Extensions of Posets of Bounded Range, with a Lean Formalization

Derek Blair · December 13, 2026 edition (PR #318, Tranche 16)

> **PDF:** [paper.pdf](paper.pdf) (49 pages, SHA-256 `9f9f893f62ee96c4e485e5bf63cd2827f824ba464aea5398b680e7be19ca2627`) was regenerated 2026-12-12 from the governing [LaTeX source](paper.tex) (SHA-256 `8c6b2b4773ef0ec4e3bb3c7bde784ab979e0d806f9a49992ee4a5fa6e36413cf`) with pdflatex (TinyTeX) on the coordinator desk, replacing the historical tranche-15 build.

## Summary

We prove unconditionally in Lean 4 (with Mathlib, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`) that for every `D ≥ 4` and every finite non-chain poset `P` of range at most `D`, the balance constant satisfies `δ(P) > (5 − √5)/10 + 1/(12 F(D))` (`PosetSharedMiddle.headline : Headline` in [Main.lean](../../lean/MathProofs/PosetSharedMiddle/Main.lean)). The formalization spans 71 Lean modules (fresh-built with `-DwarningAsError=true` and independently replayed by `leanchecker`), including the full Chan–Pak combinatorial-atlas proof of the Alexandrov–Fenchel inequality for simple strongly isomorphic polytopes and a generic H-representation simple-refinement and simultaneous Minkowski-smoothing proof for general strongly isomorphic polytopes.

Scope and proof map: [lean/docs/poset-shared-middle-budget.md](../../lean/docs/poset-shared-middle-budget.md) · Verification ledger: [VERIFY-318.md](../../VERIFY-318.md).

## Rebuilding the PDF

On a host with Tectonic 0.17.0 and its offline bundle cache (as used in Tranches I–XV):

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```
