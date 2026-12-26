# Entire all-heavy length-29 Tokushige tranche excluded

This combines the exact all-heavy subcases of neutral-block irreducibility for five rows and length 29. “All-heavy” means every row pair has a size-11 difference bucket. No claim is made about instances with even one L=(9,10,10) margin, full length-29 closure, or Lean verification.

In the zero-row-sum gauge the only heavy ordered margin vectors are Z=(11,9,9), P=(10,11,8), and N=(10,8,11). To see that the union is exhaustive: no difference bucket can exceed 11 (the length-12 four-row obstruction), and no two size-11 buckets can occur for one pair (the two-eleven obstruction). Hence the all-heavy sorted possibilities are (11,9,9) and (11,10,8). The zero sum of residues enforces equality modulo three of the counts at 1,2, so gives exactly the three vectors above. Thus their patterns are all 3^10 possible words over zero/nonzero-signed heavy phases.

Each source packet checks its own local domains (the exhaustive 72 four-row length-11 atlas with row translations), exact overlaps, and required compatible touching-edge tables; in some subcases it also checks literal neutral marked blocks. The union checker does not reverify those underlying proofs. It independently takes the closed phase records, selects **only the all-Z row** of the dense-zero source, verifies no incomplete or capped disposition, and reconstructs every signed permutation orbit. A row permutation flips edge phase if it reverses its orientation, and global sign negates all phases. The checker explicitly forms the union on all raw patterns and checks disjointness, not only a total orbit count.

| exact skew count | resolved orbits | raw patterns |
|---|---:|---:|
| 0 (all-Z) | 1 | 1 |
| 1 | 1 | 20 |
| 2 | 3 | 180 |
| 3 | 9 | 960 |
| 4 | 25 | 3,360 |
| 5 | 46 | 8,064 |
| 6 | 74 | 13,440 |
| 7 | 81 | 15,360 |
| 8 | 63 | 11,520 |
| 9 | 29 | 5,120 |
| 10 | 10 | 1,024 |
| total | 342 | 59,049 |

Explicit unresolved roster: []. The checker replayed all 342 source representatives against the entire 59,049-pattern space. There cannot be an irreducible length-29 profile with every pair heavy. The still-unresolved **length-29 problem** may have at least one L pair; this checkpoint does not classify those possibilities.

## Replay

Pass these nine source logs (in the stated order) as arguments to tokushige-29-all-heavy-union-control.js (SHA ce2ff42b247ff977c1072b63b046fd29c2aa475de5f49ed2f7cc2233eaede2e0). Their exact stored SHAs:

- tokushige-29-dense-zero-control.log: 5ffee23fc82ef3e0efc97b390e53f053fd7d85445c89b796ec4093cf68f8c0f9
- tokushige-29-high-heavy-mixed-control.log: f1ade1a90982f21f424fb55391fc45729e1eba21b7edf9d57d7a933afbdf0ff6
- tokushige-29-four-skew-control.log: e596974cd15587677a5ed51062c256a9fa04b94688276f5f53665a251504f638
- tokushige-29-five-skew-control.log: 4e37f8eefdb227856a8b498a6fc0f7dc953a89246c5285a3fef13b39f4e5fd78
- tokushige-29-six-skew-control.log: fa779167a734be4a0c0cb256742bf542d454ff9b43825c5ccf1397b5d95f1069
- tokushige-29-seven-skew-control.log: 07d5d1311945943731342d9f522897372725d508ff44c479ed3268bab9067b49
- tokushige-29-eight-skew-control.log: 495f00dc959b612845431efef19ace35106cc20fc7dd9143d5be0c4773a1b758
- tokushige-29-nine-skew-control.log: 183ec9a0e03044112e3b36d5c40721916d21632c8f74eac8acf3f075447355a9
- tokushige-29-ten-skew-control.log: 8152612dba74561bc0c797d29cebd55b0bea3d401584560c40bb69e3cdc4f4c5

Output tokushige-29-all-heavy-union-control.log SHA 80198637fd287192d5c7f227f95d8488b7282087996052750a81918c363fde34. The V8 replay read all the frozen source logs and ran the portable checker itself; no new feasibility search for L cases was performed.

This archive includes all nine underlying controls and the exact atlas. Use `sh replay.sh` for the coverage audit and `sh replay.sh --full` to regenerate and compare all nine source logs first. The root cold replays independently byte-matched six, seven, eight, nine and ten-skew source controls and the complete raw-orbit union. The earlier source tranches were independently cold-replayed when filed. This result does **not** lower the currently established cutoff of 85.
