# Thirteen-correction endpoint: spectral XOR cannot be a spectral point

The thirteen-correction case at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4) cannot have its spectral XOR in its spectral support. This excludes the entire punctured subcase. The argument also excludes **every nine-site spectral cut with at most one collapsed correction pair**, whether or not the spectrum can be punctured. The remaining thirteen-correction case must be nonpunctured and have at least one nine-site cut, with at least two correction pairs on every such cut.

This reduction depends on an exact computer-assisted search and, for the punctured case, the [published classification of binary codes](https://www.mdpi.com/2227-7390/13/15/2491). It is not an end-to-end Lean proof. The eleven- and fifteen-correction endpoint cases are separate; the overall half-distance bound remains 160.

## Closing the local nine-site shelf

The [deficient-chart replay](RANK-EIGHT-D160-W13-DEFICIENT-ONE-PAIR-EXCLUDED.md) and the [count-eleven replay](RANK-EIGHT-D160-W13-NINE-TWELVE-OR-THIRTEEN.md) leave only a full-rank chart using twelve or thirteen local corrections. Its unique even affine circuit has length four, six, or eight. The signed scalar screen leaves the six rows below. At count twelve the projected set may contain one occupied paired position; both pair counts are checked. At count thirteen it cannot contain a collapsed pair, since the thirteen projected positions already use all thirteen corrections.

The ordered stabilizer search applies three symmetry-reduced branch steps and partitions the leaf calls by residue modulo eight. All eight shards terminate for every row, with zero opposite-mean survivors:

| Local count | Circuit length | Centered weight | Mean budgets at zero / one pair |
| ---: | ---: | ---: | ---: |
| 12 | 4 | 84 | 16,839 / 9,625 |
| 12 | 6 | 90 | 0 / 0 |
| 12 | 8 | 72 | 0 / 0 |
| 13 | 4 | 87 | 3,130 / inapplicable |
| 13 | 6 | 81 | 110,064 / inapplicable |
| 13 | 8 | 99 | 0 / inapplicable |

These are representative mean evaluations, not counts of distinct Boolean functions. The audit checks all 48 terminal shard summaries and their manifests. The [previous orbit controls](RANK-EIGHT-D160-W13-NINE-TWELVE-OR-THIRTEEN.md) cover depth three as well as depth two.

## Global implication

The [punctured-spectrum existence result](RANK-EIGHT-D160-W13-PUNCTURED-NINE-LOW-PAIR.md) proves that a punctured spectrum must have at least one full-rank nine-site cut with at most one correction pair. This applies to every correction rank; its input is the published [26,8,10] classification and the independently checked processing of all 35,257 eligible projective spectra. The local exclusion above contradicts that cut.

The [no-nine exclusion](RANK-EIGHT-D160-W13-NO-NINE-EXCLUDED.md) independently forces at least one nine-site cut in every remaining candidate. Requiring two repeated pairs for *every* such cut now governs the nonpunctured case.

## Replay

Decode and unpack the archive `w13-nine-final-evidence.tar.gz.b64`. It contains the C++ solver, signed scalar screen, orbit control, terminal files and an independent manifest audit. See `w13-nine-final-replay.txt` for exact arguments. The published code dataset is linked from the punctured-spectrum report and is not redistributed here.
