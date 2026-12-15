# Counting linear extensions and minimizing jumps

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](../../lean/MathProofs/PolyspacePoset/Headline.lean) · [Verification](../../VERIFY-176.md) · [Research reports](../../research/reports/2026-11-29-polyspace-poset-algorithms/)

For a finite labelled poset the paper gives deterministic polynomial-space algorithms for the full jump histogram and minimum jump number in $O^*(2.4889^n)$ bit time, and for the number of extensions alone in $O^*(2.47144^n)$ bit time.

For a strict order matrix on numbered vertices, `PolyspacePoset.Machine.headline` proves the count, attainment and optimality of the reported minimum, polynomial live space and the stated time bound under explicit indexed charges. Counts use power-of-two residues. The proof checks Pascal rows, descending products, record encodings, bit-serial addition and multiplication. Relating every charged operation to a bit-level execution remains open.

For arbitrary labelled lists, `PolyspacePoset.count_and_jumps` verifies every histogram bin. Its separate bank-based evaluation uses at most $5(n+1)^8(2.4889)^n$ subset candidates.

For the faster counter Lean verifies the signed choices, strict gates, weighted midpoint recursion, frame and magnitude bounds, and the independence of the two nested residual selections. Recovery still assumes the volume identity. The four prices have a verified numerical combination. Their derivation for the full evaluators remains open.

## Reproduction

The source uses LaTeX with Latin Modern. The PDF was typeset with Tectonic 0.17.0 and the cached default v33 bundle. From this directory, with the same bundle available locally, use

~~~sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
~~~

[Independent checks](checks.py) use Python 3 and the standard library. They compare finite examples using exact fractions, direct permutations and small core decompositions. The exhaustive routines are test oracles. They give no asymptotic guarantee.
