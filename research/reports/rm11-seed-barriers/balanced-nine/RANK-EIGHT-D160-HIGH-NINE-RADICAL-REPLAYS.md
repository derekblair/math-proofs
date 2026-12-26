# Four high-count nine-site templates excluded by radical-half replays

This is a set of partial exact exclusions at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). Each row rules out that particular full-rank template, not every template with the same local count. No Lean verification or improvement to the overall distance cap is claimed.

The [radical correlation bound](RANK-EIGHT-D160-NINE-SITE-RADICAL-CAPACITY.md) tests every possible nonzero phase radical and choice of opposite-support half. Write T for total flips, k for local corrections, and w for centered weight. At p collapsed pairs the required correlation is `2*k + 2*(w-(51+3*T))/3 + 4*p`. For a radical and half with bound U, discard it if U is below the p=0 requirement; otherwise clip its pair cap to the integer capacity of this inequality. Retain one radical per coordinate-permutation orbit preserving both the signed template and the distinguished peak. The fixed-half replay enforces the required XOR of corrections in the odd half in addition to global XOR. It also clips the opposite-half correction count by the number of centered zeros there minus the required correlation.

In the first, third and fourth rows there are as many local corrections as total flips, so there cannot be any collapsed pairs. In the second row the cap initially permits one pair, but the bound U≤24 rules out one and reduces the case to zero. At each leaf the solver tests the local palette, quadratic phase rank, signed pins and opposite means under the actual total weight and opposite site count. The scalar counts below are after early admissible cuts and need not agree with an unrestricted local scalar count.

| Total flips | Local count | Weight | Signed extra | Groups | Scalar | Rank six | Signed pins | Opposite checks |
|---:|---:|---:|:---|---:|---:|---:|---:|---:|
|11|11|87|3 positive|6|325,824|107,808|192|192|
|13|12|90|15 negative|4|0|0|0|0|
|13|13|87|3 positive|6|1,383,392|503,888|22,336|22,336|
|15|15|87|3 positive|45|3,599,944|1,370,560|43,744|43,744|

All opposite checks failed. The last row's radical-half key (60,1) is partitioned further. At the chosen peak, only one or three positive count placements can occur. Keeping the radical fixed, the positive subsets have respectively eight and 139 permutation orbits. The groups use eight residues in the first case and 32 in the second; the remaining five radical-half keys are unsharded.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-fixed-half.cpp -o /tmp/rm9-half
{
  python3 rank-eight-d160-high-nine-fixed-halves.py 11 11 3 1 0
  python3 rank-eight-d160-high-nine-fixed-halves.py 13 12 15 -1 1
  python3 rank-eight-d160-high-nine-fixed-halves.py 13 13 3 1 0
  python3 rank-eight-d160-high-nine-fixed-halves.py 15 15 3 1 0
} | while read -r t k e sign cap r h; do
  if [ "$t:$r:$h" = 15:60:1 ]; then
    for n in 8 32; do
      q=1; if [ "$n" -eq 32 ]; then q=3; fi
      for ((i=0;i<n;i++)); do
        R7_RAD="$r" R7_H="$h" R7_POS_QTY="$q" R7_POS_TOTAL="$n" R7_POS_INDEX="$i" /tmp/rm9-half "$t" "$k" "$e" -1 "$sign" 0 "$cap"
      done
    done
  else
    R7_RAD="$r" R7_H="$h" /tmp/rm9-half "$t" "$k" "$e" -1 "$sign" 0 "$cap"
  fi
done
```
