# A no-nine spectrum exists in the eleven-correction relaxation

In the remaining eleven-correction case at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the [rank-nine reduction](D160-W11-ALL-RANKS-LOW-PAIR-SHELF.md) forbids any nine-site cut. That constraint alone cannot rule out the spectrum: there is an explicit 29-point set in the eight-dimensional binary space with full affine rank, total XOR zero outside the set, and smaller-side cut counts

| Smaller side | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|
| Count | 26 | 54 | 48 | 63 | 64 |

The exact verifier gives the 29 point labels and checks all 255 nonzero directions. This is a spectral point configuration only, **not** a signed spectrum compatible with eleven corrections, a balanced truth table, or a counterexample to the open problem.

## Related cuts and a finite obstruction

All these short sides have full affine rank because the maximum absolute imbalance of an ambient character is nine. If a short side has an affine coloop, delete it and use a local character that separates that one point. The paired extension inequality forces the four cells to have sizes 1, 9, 9, 10: for a ten-side, the 19-point other side splits 9/10; for an eleven-side, the 18-point other side splits 9/9. The three associated cuts have sizes 10, 10, 11, and the singleton is a coloop in all three. The total XOR belongs to the even cell of size ten, so is never this singleton. The no-nine example has 27 such triangles, giving 54 ten-side coloop incidences and 27 eleven-side incidences. The two kinds of short charts are therefore not freely independent.

One possible simplification is to merge four distinct spectral points into their XOR. A merge preserves even evaluation weights. To keep minimum weight at least ten, no weight-ten word can meet those four columns twice or more, and no weight-twelve word can meet all four. The explicit sample has no such merge: its verifier tests every four-subset against those exact conditions. This shows why a search restricted to spectra that reduce to length 26 would miss genuine spectral possibilities.

We also audited the reverse reduction from the [complete published binary [26,8,10] classification](https://www.mdpi.com/2227-7390/13/15/2491) and its [version-2 generator matrices](https://zenodo.org/records/16419741). The eligible parents have all weights even and at most 18. There are 35,323 parents, including 66 with a repeated column. If a point q is replaced by four distinct points whose XOR is q, a weight-eighteen parent word may hit at most one of them and a weight-sixteen word may hit at most three. Enumerate cliques in the graph in which no weight-eighteen word can hit both endpoints, then check the XOR, the weight-sixteen condition and literal set distinctness. It yields 312,917 parent-and-expansion records, including 312,834 whose expansions contain zero. These are record counts, not counts up to linear equivalence. The 83 records not containing zero are literally distinct and fall into 80 classes under invertible linear maps. A separate check starts from their actual columns, checks every evaluation weight and reverse merge, and enumerates isomorphisms by extending a basis while matching arithmetic coordinate colours.

The anchored two-half code screen starts with 480 plausible no-nine weight profiles. The exact size-ten and size-eleven tests leave 377 and 362 profiles respectively; the size-twelve test leaves those same 362. These are necessary profile tests, not a classification of actual spectra. The C++ bounded integer and congruence search matches brute force on 5,460 independent systems. No end-to-end Lean verification or novelty claim.

Decode [the replay bundle](w11-no-nine-spectral-diagnostic-1552.tar.gz.b64) and unpack it. Run `bash replay.sh <version-2 archive>` with C++20 and Python 3. The archive digest is pinned; the published dataset itself is not redistributed.
