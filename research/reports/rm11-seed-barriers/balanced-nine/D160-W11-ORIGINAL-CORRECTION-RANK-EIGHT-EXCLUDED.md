# Eleven corrections at half-distance 160 have affine rank at most seven

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the eleven-correction branch at half-distance 160 cannot have original correction affine rank eight or nine. The earlier [rank-nine exclusion](D160-W11-ORIGINAL-CORRECTION-RANK-NINE-EXCLUDED.md) and the new exact rank-eight closure below give the bound. Rank seven and lower, the full endpoint, and the original problem remain open. Nothing here is verified end to end in Lean.

## Why a heavy ten-site chart must exist in the residual rank-eight branch

The [nine-site closure](D160-W11-RANK-EIGHT-NINE-SITE-BRANCH-EXCLUDED.md) excludes any nine-site spectral cut at original correction rank eight. In the no-nine case the [anchored profile ledger](D160-W11-NO-NINE-SPECTRAL-DIAGNOSTIC.md) forces at least three ten-site cuts. We need only one. Every such side has full affine rank seven, since a nonzero tangent form constant on the ten sites would give a lift with at most nine sites from the opposite nineteen.

The [low-pair replay at rank eight](D160-W11-RANK-EIGHT-LOW-PAIR-TEN-SHELF.md) rules out a ten-site chart carrying zero or one collapsed pair. By the [original correction pair census](D160-W11-ALL-RANKS-LOW-PAIR-SHELF.md), rank eight allows at most three collapsed pairs in a direction. So the selected chart carries exactly two or exactly three. The full projected correction support has affine rank at least six throughout; neither the local nor the whole projected support is assumed independent.

## Exact two- and three-pair shelves

The signed affine relation generator gives 27 normalized ten-site charts. For each pair count (pin{2,3}) check every occupied local count (0le kle11-p), every allowable negative-sign parity, and the signed Walsh palette. The baseline phase must have degree at most two: the change from this baseline induced by the actual correction set is itself quadratic. For each possible radical half, the number of centered zeros bounds the number of available opposite positions, so the global maximum over those halves is a safe necessary bound before the signed exact placement search. These are necessary filters only.

The surviving exact search has the following terminal counts:

| Total collapsed pairs | Signed chart-and-count groups | Opposite budgets before reuse | Surviving means |
|---:|---:|---:|---:|
| 2 | 65 | 8,835 | 0 |
| 3 | 51 | 4,058 | 0 |

Both cases use the exact signed affine quotient, projected-rank floor six, and [projected meet-in-the-middle check](D160-W11-ORIGINAL-CORRECTION-RANK-NINE-EXCLUDED.md). Total and locally occupied pairs are separate; the search does not assume all collapsed pairs are visible on the selected side. In particular the three-pair runs can have fewer than three locally occupied corrections. No incomplete, timed-out or assertion-failed process is used as an exclusion.

Every possible rank-eight candidate would have one of these two types of chart. Both are impossible, closing rank eight in the same eleven-correction branch in which rank nine was already excluded.

Decode [the exact replay bundle](w11-rank8-heavy-closure-1722.tar.gz.b64), unpack and run `bash replay.sh` with C++20 and Python 3. It regenerates the normalized signed charts and scalar bank, and checks the exact recorded count and zero opposite result of every terminal group. The nine-site proof and the previous spectral profile and low-pair results are dependencies, not silently assumed conclusions from this local replay.
