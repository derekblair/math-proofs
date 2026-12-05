# All eight size-two first-parallel-class orbits excluded at rank 572

The ordered-axis stabilizer of the fixed rank-572 two-zero chart has 576 orbits on possible first singleton parallel classes, eight of size two. In the two-maximum-spread fibre on axes 01|23 and 02|13, this packet closes the six remaining size-two orbits in addition to the earlier diagonal and P3 results. Thus all 16 literal partitions in the eight smallest ordered-axis orbits are excluded within that fibre. This does **not** exclude all rank 572 (568 other orbits and other spread profiles remain), the other candidate charts, or plane existence.

Each maximal spread has four fixed 0022 blocks and a 1111 parallel class. Two maxima force the dual singleton graph K4,4 and use its two parallel sides. This gives 24 second classes after fixing one first class; the third spread has a=0 or 1 fixed 0022 and equally many 1111 blocks. The exact prior state join is reused: for each compatible pair of maxima, construct all literal third states, and select each entire third spread in the 336-column exterior cover. The label-preserving equivalence from each orbit representative to its mate preserves these geometry conditions. No relabeling outside the actual chart stabilizer is implied.

## A fixed special row sharpens both geometric gates

Let L be one of the six shared lines, and suppose the special spread containing L and its opposite line has already been selected as an exact literal state. It fixes one row of the matched-line resolution at L: the other nine blocks through that outside intersection. An actual resolution uses each off-L tangent exactly once, so these nine tangent blocks are unavailable in any other row.

Suppose L is shared by P and Q, with opposite planes R and S. An ordinary remaining row partitions K outside L into nine blocks. Each secant of K not internal to R meets that subplane exactly once; an internal line meets it four times. As L meets R at one point, each row covers 12 points of R, hence has exactly one internal R line by the equation 12 = 9 + 3. The same holds for S. No internal line of P or Q avoids L. For a safe overapproximation, allow the union of every 1123/1222 interior line for R and S, retaining their identity. Concatenating alternative lines from incompatible interiors can only add candidate rows. If a required fixed exterior tangent has no such row, every actual pair of interior choices fails. P1 and P4 close with this necessary missing-support guard.

For P2 and P7 use the stronger exact pair guard. Enumerate all remaining nine-block rows once in the literal union, recording its seven exterior tangent identities and its one R and one S line. For each of the 48×48 exact interior pairs, each side supplies eight admissible off-L lines once the fixed special row is removed. Filter union rows by those two literal interior domains, and require an exact partition of the 56 fixed exterior tangent IDs and the sixteen interior tangent IDs into eight rows. Checking all 72 required block columns is exact for that interior pair at this matched line. A cheap exterior-support mask can only reject impossible pairs. The test is applied to both mates of the maximum axes, and also to each mate of the specific third spread when necessary. Different maximal assignments and different fixed third spreads must not share a negative cache key. Any solver work cap is inconclusive and is not used to reject a chart.

## Complete bounded search and independent cross-check

| Size-two orbit representative | Third-spread states | Exterior terminal visits | Outcome |
|---:|---:|---:|---|
| P0 | 134,624 | 0 | Earlier diagonal exterior obstruction |
| P1 | 190,454 | 408 | Fixed-row tangent support |
| P2 | 133,190 | 184 | Exact interior-pair matched-line gate |
| P3 | 189,378 | 0 | Earlier exterior obstruction |
| P4 | 190,454 | 408 | Fixed-row tangent support |
| P5 | 270,172 | 0 | Exterior obstruction |
| P6 | 189,378 | 0 | Exterior obstruction |
| P7 | 267,118 | 184 | Exact interior-pair matched-line gate |

The six new orbits contribute 1,240,766 third-spread states; the two earlier orbits are referenced, not counted as fresh geometry work. The independent exterior audit uses point-first 32-point covers and reconstructs all 336 required literal pair columns. For positive abstract-seed cases it enumerates every literal exterior terminal, and compares the complete literal exterior set, not only the number, against the primary emitted tape. The deduplicated per-orbit exterior sizes for P1, P2, P4 and P7 are respectively 46, 6, 46 and 6. The independent matched-line checker enumerates actual 48-by-48 literal interior pairs directly, with no forced-row, support-union, or paired-union optimization from the primary engine. Every exterior in independent replay has a single matched line with zero interior pairs. For P1 the 46 failures are all at 01; for P2 all six are at 01; for P4 they split 44 at 01 and two at 02; for P7 they split four at 01 and two at 03. Each witnessed empty relation checked all 2,304 interior pairs.

The bounded batch did not establish a performance improvement or formalize ambient geometry in Lean. Replay with sh replay.sh in the repository; the exact earlier chart and symmetry inputs and the baseline unguarded exterior solver are sibling dependencies. Recorded exact result files are checked byte-for-byte. No other chart or first-class orbit was scanned in this batch.
