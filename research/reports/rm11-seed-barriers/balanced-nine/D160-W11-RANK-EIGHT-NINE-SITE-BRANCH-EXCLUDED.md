# Rank eight cannot have a nine-site cut at half-distance 160

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the eleven-correction branch at half-distance 160 cannot have both original correction affine rank eight and a nine-site spectral cut. This is an exact computational exclusion. The **ten no-nine profiles** from the [rank-eight ten-site shelf](D160-W11-RANK-EIGHT-LOW-PAIR-TEN-SHELF.md) remain open, so rank eight itself is not closed. This is not a Lean proof.

The [earlier nine-site pair bound](RANK-EIGHT-D160-W11-QUADRATIC-PAIR-SHELF.md) forces at least three collapsed pairs. At rank eight the [even-relation census](D160-W11-ALL-RANKS-LOW-PAIR-SHELF.md) allows at most one such direction and at most three pairs in it. Thus the nine-site side is unique and its chart has exactly three collapsed pairs, leaving eight distinct projected correction sites. The projection from the original correction domain to the seven-dimensional chart loses at most two dimensions, so the eight sites have affine rank at least six. **They need not be independent.** The rank-five lower bound on the nine-site spectral side follows from the [uniform opposite-cell argument](D160-W11-RANK-EIGHT-LOW-PAIR-TEN-SHELF.md).

## A signed scalar filter that allows one relation

The eight projected correction sites, and every subset of them, have at most one even affine relation. For a visible subset of size (k), append a uniform global bit to the frequency evaluation. This does not change its absolute Walsh sums. When the subset is affine independent the (k) evaluation bits are jointly uniform. Otherwise they are uniform subject to a single parity equation on the unique even circuit, whose length is (hin{4,6,8}). Both sign parities are tested, and if the circuit is the whole subset its sign parity equals the known negative-count parity at zero. Thus the exact absolute Walsh quotas can be computed by summing binomial products on the circuit and its complement.

For every frequency enumerate all signed scalar values compatible with the centered ternary spectrum, the correction XOR and the palette. For every subset of absolute magnitudes, the number of frequencies confined to that subset cannot exceed its exact quota. The independent and one-relation quota tests are both necessary. At each rank we also require enough possible zeros in the opposite radical half for exactly three pairs.

Begin with all 27,424 normalized signed nine-site presentations of spectral affine rank 5, 6 or 7. The scalar and capacity checks leave 18,299 chart/count/parity rows. Dual affine relation columns and their sign syndromes reduce those to 22 signed chart/count representatives. Equality of those marked relation data gives a coordinate permutation preserving affine relations and a restoring affine sign character. Only equivalent charts are identified; the exact lifts still test all possible signed local corrections and paired-slot placements.

## Exact terminal checks

All 22 representative searches terminate. The only representative with any opposite budget has spectral rank six, eight local corrections, centered weight 72 and normalized signed extras 15+, 51+. It has 580,608 opposite budgets, all rejected. This exact run retains the full projected-rank floor six and does not assume independence.

A second implementation handles this last chart by projecting onto the six-dimensional spectral quotient, normalizing the lifts by a shear, and deriving the zero-XOR half-phase. The only scalar affine flag is constant one. It tests all four possible numbers of *occupied* paired sites, from zero to three, with exactly three total collapsed pairs. The independent path has 13,608 opposite budgets and no survivor. The different counts reflect different quotients and necessary filters, not different totals of actual functions.

Decode [the exact replay bundle](w11-rank8-nine-closure-1722.tar.gz.b64), unpack and run `bash replay.sh` with Python 3 and C++20. It rederives the scalar bank and checks all terminal rows, including the independent quotient replay. No timeout is counted.
