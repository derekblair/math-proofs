# Short witnesses for jump numbers of chain substitutions

[Paper](paper.pdf) · [Plain TeX source](paper.tex) · [Lean theorem map](../../lean/docs/compressed-jump-number.md) · [Verification record](../../VERIFY-150.md)

For a poset on `q` types expanded into chains of total length `N`, every attainable jump count has a witness using at most `5q² + 4q` powers. Each base has at most two letters and each exponent is at most `N`. This includes a maximum. The paper also proves a reduction of exact interpolation to at most `2q` letters, a four-copy test for repeated GreedLex steps, and an upper bound that can certify an optimum.

The [executable generator](../../lean/MathProofs/CompressedJump/Produce.lean) takes the quotient and lengths alone. [`greedy_generation`](../../lean/MathProofs/CompressedJump/Main.lean) proves it preserves every choice of GreedLex with the stated index tie break. Its output uses at most `2(4q+10)q` powers, each base of length at most `2q` and exponent at most `N`.

The [research dossier](../../research/reports/2026-11-29-compressed-jump-number/) proposes a faster direct scheduler. Lean verifies its local batching and terminal rules. The global `O(q³ log(q+1))` elementary operation bound remains open. The paper separates this claim from the formal resource counts for the implemented longest-prefix generator. No priority claim is made.

## Build

Run the following command from this directory with plain pdfTeX. All content is in the source file.

```sh
pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

## BibTeX

```bibtex
@misc{compressedjump2026,
  title = {Short witnesses for jump numbers of chain substitutions},
  year = {2026},
  month = dec,
  note = {Draft preprint accompanying math-proofs PR 150},
  url = {https://github.com/derekblair/math-proofs/pull/150}
}
```
