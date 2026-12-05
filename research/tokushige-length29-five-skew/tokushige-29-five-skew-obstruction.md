# Tokushige length 29: exactly five skew margins, all pairs heavy

This is a disjoint exact computer-assisted tranche. Its hypotheses are all ten pair margins heavy, exactly five nonzero heavy phases, and an irreducible five-row length-29 profile. No conclusion about higher skew tranches or any light margin, and no Lean claim.

Use the earlier zero-row-sum gauge, four-row length-11/12 atlas, and two-eleven obstruction. The ten lexicographically ordered edges have phases 0,1,2 denoting Z=(11,9,9), P=(10,11,8), N=(10,8,11). Relabeling rows flips a heavy phase when it reverses the edge orientation; global sign negates all phases. The portable census visits all signed permutation orbits and checks raw multinomial coverage. In this five-skew subcase 46 representatives cover C(10,5)*2^5=8,064 raw patterns.

The exact local test and complete coverage argument are as in tokushige-29-four-skew-obstruction.md. Heavy-fiber domain = 72 four-row templates times 27 translations, realized as normalized raw weighted profiles. Distinct affine constraints intersect in nine raw types, with exact per-type overlaps required. For touching edges orient outward at the common row. If the outward heavy phases are a,b and the recentered differences are U,V, the third oriented difference is V-U+b-a. Hence each compatible pair of fiber projections must occur as first row and first column of a 3-by-3 table with given ordered axes and its prescribed exact cyclic diagonal. The code enumerates all such tables and independently recovers all 27 distinct used compatibility sets by choosing the first row and column and the center cell, rather than the first two full rows.

All 46 phases ran with fixed per-orbit caps of 2,500 visited nodes and 12,000 proposals. Each visited node selected only the canonicalized first fiber. Either its choice already empties another domain or every candidate in a smallest remaining domain kills a third domain. Neither a margin overflow nor a neutral-block check was needed. No second accepted selection, cap, unresolved terminal, or uncovered-tail search; the portable output explicitly records unresolved=[]. This excludes each stated orbit by compatibility of partial local profiles alone.

| pattern | accepted depth-one states | proposals | empty future domains |
|---|---:|---:|---:|
| 1111100000 | 16 | 1076 | 1060 |
| 2111100000 | 76 | 1208 | 1132 |
| 1211100000 | 94 | 1234 | 1140 |
| 2211100000 | 76 | 1208 | 1132 |
| 1121100000 | 57 | 2066 | 2009 |
| 2121100000 | 5 | 982 | 977 |
| 1221100000 | 23 | 1025 | 1002 |
| 1110110000 | 7 | 1058 | 1051 |
| 1210110000 | 21 | 1994 | 1973 |
| 2210110000 | 12 | 1968 | 1956 |
| 1220110000 | 33 | 597 | 564 |
| 2220110000 | 7 | 536 | 529 |
| 1101110000 | 57 | 2062 | 2005 |
| 1201110000 | 345 | 2664 | 2319 |
| 2201110000 | 77 | 2102 | 2025 |
| 0111110000 | 31 | 1110 | 1079 |
| 0211110000 | 77 | 2106 | 2029 |
| 0221110000 | 76 | 1208 | 1132 |
| 1102110000 | 132 | 2236 | 2104 |
| 2102110000 | 30 | 2004 | 1974 |
| 1202110000 | 422 | 1869 | 1447 |
| 2202110000 | 23 | 1018 | 995 |
| 0112110000 | 27 | 1104 | 1077 |
| 0212110000 | 70 | 2097 | 2027 |
| 0222110000 | 76 | 1208 | 1132 |
| 1210210000 | 0 | 972 | 972 |
| 1120210000 | 22 | 1018 | 996 |
| 1201210000 | 70 | 2092 | 2022 |
| 0111210000 | 77 | 2106 | 2029 |
| 0211210000 | 44 | 2045 | 2001 |
| 1021210000 | 73 | 1120 | 1047 |
| 2021210000 | 66 | 1114 | 1048 |
| 0121210000 | 132 | 2232 | 2100 |
| 0221210000 | 70 | 2097 | 2027 |
| 1001110100 | 398 | 2766 | 2368 |
| 2001110100 | 187 | 2320 | 2133 |
| 0101110100 | 30 | 2008 | 1978 |
| 0201110100 | 46 | 2046 | 2000 |
| 0011110100 | 24 | 1992 | 1968 |
| 0021110100 | 46 | 2046 | 2000 |
| 1001120100 | 168 | 2296 | 2128 |
| 2001120100 | 398 | 2768 | 2370 |
| 0011101100 | 15 | 1002 | 987 |
| 0021101100 | 23 | 1023 | 1000 |
| 0012101100 | 72 | 1124 | 1052 |
| 0102021100 | 14 | 1002 | 988 |

Totals: 3,845 visited nodes, 74,929 proposals, 71,084 empty-domain failures. Largest single-orbit load 422 visits and 2,768 proposals. Every other scope remains untreated by this artifact.

## Replay

Run tokushige-29-five-skew-control.js with Node and the frozen 72-template JSON as the sole argument. Input SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77. Source SHA efa6c92c15ca312b43b9da9cbb58013c1d3586d7d628198c57dac6ef9d0502aa. Exact V8 portable replay log SHA 4e37f8eefdb227856a8b498a6fc0f7dc953a89246c5285a3fef13b39f4e5fd78 (12,499 bytes). The independent table equality checks and exact unresolved list were both verified in that replay.
