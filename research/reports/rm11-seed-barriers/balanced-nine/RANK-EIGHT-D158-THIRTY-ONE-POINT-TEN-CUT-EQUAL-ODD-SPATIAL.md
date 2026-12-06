# The three odd spatial supports cannot all coincide

In the 31-point rank-five minimum-ten branch of the weight-136, half-distance-158 reduction, no surviving signing has identical spatial supports in the three five-site opposite cells **after their XOR-zero translations**. This removes that common-support subcase in all six short signed orbits. It does not remove the case of two equal supports, three distinct supports, other cut ranks, or the original conjecture.

## Enumeration and signed filter

Normalize the three odd supports by the independent quotient shears, and give each at most two negative sites with a quotient character. The six short signings and the [first-cell orbit reduction](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-FIRST-ODD-ORBITS.md) preserve the statement that the three normalized odd supports coincide: the same linear tangent map acts on all three after XOR normalization. Project the first signed-cell representatives to their unsigned spatial supports. This covers every required unsigned orbit, since any spatial support can first be given the all-positive signing and reduced by a short stabilizer. At each projected representative, restore **all** sixteen normalized signings on each odd cell. The odd cells may be permuted while fixing the even cell and the short one. Thus it suffices to take the 816 multisets of three odd signings.

If the identical odd support has coefficient $a$ at frequency $y$, and the even support has coefficient $d$, the maximum unsigned opposite magnitude is $\max(|3a+d|,|a-d|)$. The replay tests all six-site even supports against this inequality at all nonzero tangent frequencies. On the pure quotient directions the sizes 5/5/5/6 already give the required magnitudes one. Purely local even choices alone do not certify spatial consistency; the replay tests actual six-site subsets.

For the signed filter, let $k$ count nonzero odd signed residues at a given frequency. Even if the even residue could be freely chosen at each frequency, the minimum contributions to the number of ambient zeros are

| Nonzero odd residues $k$ | Short residue zero | Short residue nonzero |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 0 | 2 |
| 2 | 2 | 2 |
| 3 | 0 | 1 |

The minimum is checked for each tested odd triple by a separate scalar calculation over every ternary even value. At every common support with any unsigned extension, the budget of twelve already forces the three odd signings to be identical. The replay still computes the pressure for **all** 816 sign multisets before discarding any. It tests all 64 relative sign assignments of every compatible six-site even support against every remaining signing triple, using the [packed pair formula](pair-screen.py) and periodic direct scalar cross-checks. No restriction on the even sign count is imposed.

| Short support / negative mask | Common-support representatives | Compatible even supports summed over those representatives | Full signed comparisons |
|---|---:|---:|---:|
| 0003033f / 00000000 | 22 | 2,894 | 2,963,456 |
| 000f8117 / 00008000 | 30 | 0 | 0 |
| 0003035f / 00020200 | 247 | 16,065 | 16,130,624 |
| 0003059f / 00000080 | 188 | 0 | 0 |
| 00031557 / 00001440 | 103 | 7,486 | 7,605,504 |
| 00178117 / 00008000 | 72 | 1,324 | 1,355,776 |

These are counts on the replay's representative roster, not counts of distinct global configurations. There are no hits. The smallest zero count among comparisons not filtered in advance was 24; no stronger lower bound than 13 is claimed for filtered configurations.

## Replay

Run `bash replay-equal-odd.sh | diff - equal-odd-signed.log` in this report's directory. This compiles the [orbit generator](first-odd-orbits.cpp) and [standalone replay](equal-odd-signed.cpp). The [recorded exact output](equal-odd-signed.log) gives all surviving unsigned cells and full signed comparison counts. This is an externally verified exhaustive reduction, not an end-to-end Lean proof of the subcase or of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
