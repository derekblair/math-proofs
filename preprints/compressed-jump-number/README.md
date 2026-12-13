# Short witnesses for jump numbers of chain substitutions

[Paper](paper.pdf) · [Plain TeX source](paper.tex) · [Lean theorem map](../../lean/docs/compressed-jump-number.md) · [Verification record](../../VERIFY-150.md)

For a poset on `q` types expanded into chains of total length `N`, every attainable jump count has a witness using at most `5q² + 4q` powers. Each base has at most two letters and each exponent is at most `N`. This includes a maximum. The paper also proves a reduction of exact interpolation to at most `2q` letters, a four-copy test for repeated GreedLex steps, and an upper bound that can certify an optimum.

The [direct generator](../../lean/MathProofs/CompressedJump/FastGeneration.lean) preserves the index-tied GreedLex word. It uses at most `2(4q+10)q` powers, each of width at most `2q` and exponent at most `N`. Theorem 4 and [`Fast.RAM.elementary`](../../lean/MathProofs/CompressedJump/Elementary.lean) cover both construction and scoring. For nonempty inputs the indexed schedule uses `O(q³ log(q+1))` elementary operations on `O(log(N+1))`-bit integers. A graph presenting the strict order adds cubic preprocessing.

Sections 13–15 specify the machine model and the proof. The charges concern the indexed algorithm. They do not predict the running time of Lean's evaluator. The [longest-prefix generator](../../lean/MathProofs/CompressedJump/Produce.lean) in Theorem 3 has a separate resource analysis. The [research dossier](../../research/reports/2026-11-29-compressed-jump-number/) includes additional claims outside these results. No priority claim is made.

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
