# Exact sparse signed K5 from implicit wedge rank

This proof gives a deterministic algorithm, with a checked rank promise, that does not need an input factorization, a rectangle decomposition, or a list of wedges. When two wedge matrices associated with some tagged edge role have polylogarithmic rank, the operation count is O(n + m^(18/13+epsilon)) using the cited square-multiplication upper bound 9/4. The symbolic backend and polynomial-rank tradeoffs are in POLYNOMIAL-RANK.md. The corresponding rational bit bound requires integer weights of polylogarithmic bit length or a supplied common denominator of that size per factor, and a rational bilinear multiplication backend.

The construction recognizes the promise by exact squared residual norms evaluated via weighted triangles. It falls back to a general routine when the promise fails. This is a different structured class from the one-factor rectangle result; it does not improve unrestricted K5 or assert a priority claim. There is no Lean claim or speed benchmark.

Run sh REPLAY.sh with Python 3 to reproduce the independently checked exact signed examples.
