# Consecutive powerful numbers and fixed coefficients

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean entry point](../../lean/MathProofs/Erdos366/Main.lean) · [Proof map](../../lean/docs/erdos366.md) · [Verification report](../../VERIFY-167.md)

**Verified directional bound.** Lean proves that no positive 2-full $n\le10^{27}$ has a 3-full successor. This rules out two consecutive 3-full integers with smaller member at most $10^{27}$. The proof checks a partition of the canonical triples, handles $10^{27}+1$ separately, and derives the original Boolean search result. See [the theorem statements](../../lean/MathProofs/Erdos366/Extended.lean) and [the region cover](../../lean/MathProofs/Erdos366/Cover.lean).

Lean also proves the fixed-coefficient local criterion and counts, and checks the numerical part of the restricted Pell argument. The all-height Pell exclusion uses two explicit classical inputs.

The multiplier count for the Pell search is **1,875**. The larger number 2,322 in the archived log includes preliminary checks. Section 5 and the [corrected dossier note](../../research/erdos366-consecutive-three-full/kernel-Pell/README.md) explain the difference.

## Reading and reproduction

- For the question and its direction see [Erdős problem 366](https://www.erdosproblems.com/366). The [earlier band search](https://github.com/derekblair/math-proofs/pull/139) already reports larger heights.
- For the two inputs to the Pell exclusion see [Bennett and Walsh, Theorems 1.1 and 1.2](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf). [Walsh, Theorem 4.1](https://publi.math.unideb.hu/paper/991/download/10_5486_PMD_2004_3204.pdf) gives Cohn's earlier subfamily.
- Run `pdftex -no-shell-escape -halt-on-error paper.tex` in an isolated directory containing the source. Only plain pdfTeX and its standard fonts and Unicode mapping are required.
- The [independent checks](checks/) are self-contained and read no dossier files. Their inputs, dependencies, expected results and limits of verification are in the [report](../../VERIFY-167.md).

The [original dossier](../../research/erdos366-consecutive-three-full/) also contains a separate stream for the weaker two-cubefull question. The [fourth-power search](../../research/erdos366-fourth-power-successor/) only concerns successors of that form.
