# Strict Balance Inside Designated Antichains

[Read the 12-page preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof map](../../lean/docs/designated-antichain-balance.md) · [Verification receipt](../../VERIFY-146.md)

Fix an antichain in a finite poset and choose a linear extension uniformly. Can we find a pair **within that antichain** that appears in either order with probability greater than one third?

If every outsider comparable with some designated label misses at most one label, four designated labels suffice. Both probabilities are at least `1/3 + 10/(3(n+4)²)` for a poset of size `n`. A seven-element example shows why three labels cannot suffice. The same threshold holds for omissions disjoint on each side, with a different margin.

The paper also treats larger side caps, conflict budgets, marked gaps in order polytopes and the limiting pin probability `1/9`. Sharpness for abstract perimeter mixtures does not imply sharpness for actual posets. The general 1/3–2/3 conjecture remains outside these results.

The [Lean family](../../lean/MathProofs/DesignatedAntichainBalance.lean) uses the repository's Lean 4.35.0 pin. The [original research dossier](../../research/reports/2026-11-29-designated-antichain-balance/) is preserved separately.

## Rebuilding the paper

Run from this directory with pdfLaTeX. The receipt identifies the TeX environment used for the two byte-identical builds.

```sh
export SOURCE_DATE_EPOCH=1797120000
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
sha256sum paper.tex paper.pdf
```

| File | SHA-256 |
|---|---|
| `paper.tex` | `6429caea8efaab3652340e0428a7a60eb43dd9bf5f54ba623242be5895875873` |
| `paper.pdf` | `f18cdaa3a3b08a877c7a63d858555f3a55109b295bd0d5c717246635336ccdb3` |

## Citation

```bibtex
@misc{designatedAntichainBalance2026,
  title = {Strict Balance Inside Designated Antichains},
  year = {2026},
  note = {Draft of 13 December 2026, with Lean formalization},
  url = {https://github.com/derekblair/math-proofs/pull/146}
}
```
