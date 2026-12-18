# Distance 158, 41 or more spectral points: minimum cut at least sixteen

This is an exact branch exclusion in the weight-136, rank-eight reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The corrected [size-fourteen result](RANK-EIGHT-D158-THIRTY-NINE-OR-MORE-POINTS-MINIMUM-AT-LEAST-FIFTEEN.md) leaves size fifteen as the next case. Here the ambient sizes are 43 and 41, with correction budgets zero and two respectively. This is not a Lean proof or a solution of the original problem.

The budget-four rank obstruction forces every cut side to have affine rank seven. At size fifteen its binary affine relation code has dimension seven. Enumerate even relation codes of minimum weight at least four by extending a four-dimensional subcode. The exact extension generates the lexicographically least splitting of each column multiset modulo adding a parent relation to the new row. At any prefix, if a still-tied parent relation flips the current split, the chosen count must be at most half its column multiplicity. Equality keeps the transform tied; a strict inequality removes it. At the last depth, a Walsh transform checks the weights of the entire new coset. Exact linear isometries are quotiented using every relation's complete word weight and sign parity.

The last extension has 371,347 rows, which yield 3,029 unsigned classes and 197,817 distinct signed representatives. At budgets at most two, scalar bounds leave 5,892 centered rows. The exact local calculation checks 11,399 scopes and 62,859 assignments, with 6,235 scalar passes, 4,072 rank-six phases and 2,179 signed pins. The opposite-side check asserts the actual ambient size for each budget. Its one test at size 43 and its 1,174 tests at size 41 all fail.

Combined with the [upper bounds](RANK-EIGHT-D158-LARGE-SPECTRA-TOP-CUT-STRUCTURE.md), this leaves only minimum cut sixteen at size 41 and only sizes sixteen or seventeen at size 43. The 39-point case is not addressed by this replay.

Decode and extract [the exact source replay](w136-d158-min15-w2-complete-0228.tar.gz.b64), then run `bash replay.sh` with Python 3 and C++20.
