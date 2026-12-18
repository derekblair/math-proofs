# Seven flips force at least 23 unpaired twelve-site directions

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), no unpaired thirteen-site side remains in the seven-flip rank-eight branch at half-distance 160. This is an exact computer-assisted reduction, not Lean verification or a solution to the seven-flip or global problem.

The [earlier direction bound](RANK-EIGHT-D160-FIVE-SEVEN-FLIP-ELEVEN-SITE-EXCLUDED.md) makes every smaller side have at least twelve sites and forces at least 44 directions of size 12 or 13. At most 21 directions collapse a pair of the seven correction sites, so at least 23 of the 44 are unpaired. These sides have full affine rank: an annihilating direction would put at least twelve sites on one affine side of their selected row, exceeding the character bound eleven. The present replay removes unpaired size 13, making all 23 directions size 12. The length-33 weight-enumerator check with the new constraint a13≤21 additionally gives a12≥33 before subtracting paired directions.

## Exact local replay

The normalized signed basis bank gives 4,727 rows after the scalar screen at size 13. The radical-capacity check and exact coordinate deduplication leave 3,794. The sorted final manifest SHA-256 is c13843ead9eeecdfb5d68de053f7c8da821ea54d59fd6bc6cab7cbbc72de9084. Counts before the sole exceptional row are:

| Local corrections | Completed ordinary rows | Opposite budget passes, all reject |
|:---|---:|---:|
| 0 | 2 | 1 |
| 1 | 10 | 1 |
| 2 | 118 | 33 |
| 3 | 306 | 603 |
| 4 | 687 | 10,015 |
| 5 | 816 | 46,586 |
| 6 | 1,040 | 240,276 |
| 7 | 814 | 668,777 |

The last row has local count five, centered weight 71 and extras 39,62,63,70,94 with signs -,+,+,-,+. Its 736 local budget sets reduce to 133 full signed-affine representatives (SHA-256 d4fa54192ae1828e2aaaabc8bc6b06106c1e128e6352e9151f7863e936e4e1e4), as shown in the [orbit reduction](RANK-EIGHT-D160-LOCAL-CORRECTION-AFFINE-ORBITS.md). Of those representatives, 60 rejected in eight disjoint positive-orbit shards. Another 71 rejected as individually filtered cases. The two remaining representatives, 15,23,46,97,113 and 8,15,23,71,113, each rejected on all 16 values of a disjoint four-bit opposite subset prefix. The three coverage pieces are disjoint and match the set of 133 exact keys. Shard counters include repeated local bookkeeping and are never summed over the repeated opposite prefixes.

## Reproducing the cover and checks

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
g++ -O3 -std=c++20 rank-eight-d160-few-zero-pair-fast.cpp -o /tmp/rm9-zero
g++ -O3 -std=c++20 rank-eight-d160-few-larger-radical-fast.cpp -o /tmp/rm9-radical
python3 rank-eight-d160-basis-only-relation-bank.py 13 7 |
  /tmp/rm9-zero 13 7 |
  /tmp/rm9-radical 7 |
  awk '$NF>=0{print 7,$2,$4,$5,$9,$10,0,$6,$11,$7,$12,$8,$13,$3}' |
  sort -k2,2n -k14,14n | uniq >/tmp/w7-s13.manifest
test "$(wc -l </tmp/w7-s13.manifest)" = 3794
g++ -O3 -std=c++20 rank-eight-d160-few-flip-size13-full.cpp -o /tmp/rm9-s13
while read -r t k e1 e2 s1 s2 cap e3 s3 e4 s4 e5 s5 w; do
  if [ "$k $e1 $e2 $s1 $s2 $e3 $s3 $e4 $s4 $e5 $s5 $w" = \
       "5 39 62 -1 1 63 1 70 -1 94 1 71" ]; then continue; fi
  /tmp/rm9-s13 "$t" "$k" "$e1" "$e2" "$s1" "$s2" "$cap" "$e3" "$s3" "$e4" "$s4" "$e5" "$s5" |
    grep -E '^p=0 budget=[0-9]+ means=0$'
done </tmp/w7-s13.manifest
```

For the last row, build /tmp/rm9-orbit and the key file /tmp/w7-reps using the explicit seven-flip commands in the orbit report. For the two hard representatives, put each space-separated key on one line in a separate file and run each with R7_LOCAL_KEYS pointing to its singleton file, R7_OPP_NPRE=4, and R7_OPP_BPRE taking each value from 0 through 15. Check the exact FILTERED line and terminal zero for every run. Replay the other keys from the full key file with disjoint positive-orbit residues or as singleton files. Count only terminal decisions over exact keys.

The conditional count a12≥33 is reproduced by running the existing rank-eight-d160-short-shelf-counts.cpp at length 33/minimum 12 after adding `if (x[1]>21) return;` just after the MacWilliams moment loop in the leaf case and before the cost calculation for the minimum. Minimize the size-12 term by calling the resulting program with arguments 33 12 12. The constrained census is 507 integer enumerators; the unpaired lower bound 23 follows independently from the earlier 44-direction bound and does not depend on this optional refinement.
