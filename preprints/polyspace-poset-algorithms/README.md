# Counting linear extensions and minimizing jumps

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](../../lean/MathProofs/PolyspacePoset/Histogram.lean) · [Verification](../../VERIFY-176.md) · [Research reports](../../research/reports/2026-11-29-polyspace-poset-algorithms/)

For a finite labelled poset the paper gives deterministic polynomial-space algorithms for the full jump histogram and minimum jump number in $O^*(2.4889^n)$ bit time, and for the number of extensions alone in $O^*(2.47144^n)$ bit time.

The Lean theorem `PolyspacePoset.count_and_jumps` compares the histogram to direct permutation counts and proves that its first occupied bin is the minimum. The bound of $5(n+1)^8(2.4889)^n$ counts subset candidates for the full histogram. The corresponding bound for the separate plain counter is $5(n+1)^6(2.4889)^n$. Lean bounds peak reservations in a depth-first layout and proves that stored tables and partial accumulators fit. Relating all primitive operations and temporary allocations to machine costs remains open.

For the volume method Lean verifies the strict prefix comparison, signed polynomial expansion, exact division given the path identity, and the weighted price bound. Connecting the path family to the extension count and proving the evaluator prices for all input orders remain open.

## Reproduction

The source uses LaTeX with Latin Modern. The PDF was typeset with Tectonic 0.17.0 and the cached default v33 bundle. From this directory, with the same bundle available locally, use

~~~sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
~~~

[Independent checks](checks.py) use Python 3 and the standard library. They compare finite examples using exact fractions, direct permutations and small core decompositions. The exhaustive routines are test oracles. They give no asymptotic guarantee.
