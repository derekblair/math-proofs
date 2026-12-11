# Excluding the 33-point distance-158 branch

There is no 33-point residue in the weight-136, affine-rank-eight, half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). This is an exact computer-assisted exclusion of that branch. It does not settle the nine-variable balanced nonlinearity question or establish an end-to-end Lean proof.

The [earlier upper bound and lower-cut exclusions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-MINIMUM-MUST-BE-TWELVE.md) left only minimum cut twelve. A 12-point short side has full affine tangent rank seven: otherwise a second normal is constant on it, and the 21-point complementary side cannot have at least 12 points in both opposite bins. The total correction budget is ten. The [previous signed census](RANK-EIGHT-D158-THIRTY-THREE-POINTS-TWELVE-CUT-AT-LEAST-NINE-LOCAL-CORRECTIONS.md) excluded local counts through eight, leaving exactly counts nine and ten to test.

| Local corrections | Terminal charts | Oriented-row tests | Opposite tests | Surviving means |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 254 | 3,987,583 | 4,637,576 | 0 |
| 10 | 323 | 5,307,763 | 5,307,763 | 0 |

Use the strict centered-zero phase-pin condition, the signed palette and the exact opposite mean and occupancy test. The only XOR-sharded chart in these two banks is chart 495 at ten corrections; all eight shards terminated after the original unsharded run ran out of memory. Counts are work performed, not a claim of disjoint orbits across XOR shards. All five mid-weight ten-correction memory interruptions were rerun to terminal under the exact packed implementation; no interrupted process is used as evidence. Its seven-byte left row stores the coordinates, sign mask and zero-coordinate count. The full signed counts are rebuilt when testing a proposed join. An optional quadratic phase prefix screen only rejects a necessary rank or capacity condition; the later exact 128-frequency check remains in place.

The [terminal audit](w136-m33-final-terminal.log) lists recorded coverage and independent source replays. Concatenate [part 0](w136-m33-final-part-00.b64), [part 1](w136-m33-final-part-01.b64), [part 2](w136-m33-final-part-02.b64), [part 3](w136-m33-final-part-03.b64), [part 4](w136-m33-final-part-04.b64) and base64-decode; the gzip SHA-256 is `7aa2043c24b0f98c4af2c0b175c71551208fc39cb54c856679b876bcd5c95a47`. Extract and run **python3 k9-upper-1507/census-1534.py rechecked.tsv**, then compare **rechecked.tsv** with **ledger.tsv**. Run **bash replay-one.sh 136 9**, **bash replay-one.sh 123 10**, **bash replay-one.sh 495 10 0**, or **bash replay-one.sh 15 10** for one of the independently replayed sources. This checks the provided exact intake and signs; the preceding papers and reports give the reduction, finite chart derivation and lower-case exclusions. No second full opposite census or priority claim is made.

The previous [35-point exclusion](RANK-EIGHT-D158-THIRTY-FIVE-POINT-FINAL-EXCLUSION.md) and its cited larger-size exclusions left 33 as the largest remaining size in this particular rank-eight, half-distance-158 reduction. This closes that size, not the remaining smaller branches.
