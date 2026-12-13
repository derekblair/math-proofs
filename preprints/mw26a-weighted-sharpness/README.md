# Exact weighted Jacobi–Stirling counterexamples

`paper.tex` packages the five supplied weighted witnesses, a short Laguerre obstruction, exact coefficient vectors, computational Sturm root counts, and the exhaustive small-k minimum check. It credits the prior public November 24 obstruction and its `(13,7)` weight-234 example prominently. It does not refute the stated Ma–Wang theorem or the equal-weight Gessel–Lin–Zeng assertion.

All five coefficient equalities, degrees, and nonsplitting theorems compile in `lean/Mathproofs/JacobiStirling/`, with standard axioms only in the twenty printed declaration audits. The family build passed in 7.364323 seconds; the complete verification script passed in 17.097917 seconds. Consult `lean/docs/017.md` and the committed verification log for all actual commands, source hashes, and axiom outputs. No witness is parked. Crossed review remains pending.

PDF status: **missing**. The task brief assigns compilation to the coordinator's desk TinyTeX; no TeX installation or PDF compilation was performed on bakkie. Compile `paper.tex` twice with pdfLaTeX and commit `paper.pdf` before marking the PR ready. The source uses standard article, amsmath/amssymb/amsthm, longtable/array/booktabs, lmodern, geometry, and hyperref packages. Inspect the long coefficient tables and Unicode caveat rendering in the compiled PDF.

The coefficient tables contain every coefficient in ascending exponent order. Breaks inside long integers are display breaks only. Source data is [computations/witness-coeffs.json](computations/witness-coeffs.json); the same directory contains the exact generators, checkers, and execution logs.
