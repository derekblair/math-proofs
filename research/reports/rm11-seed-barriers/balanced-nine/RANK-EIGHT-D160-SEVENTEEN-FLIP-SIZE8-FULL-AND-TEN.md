# Full-rank and ten-correction eight-site sides are excluded

In the 17-flip case at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), an eight-site side must now have affine rank five or six, and 12, 14 or 16 local corrections. This is not a solution to the full problem and is not Lean-verified.

## Full affine rank at eleven corrections

[The other full-rank counts](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md) were excluded earlier. At (k=11) the normalized eight-site basis has eight peaks, each with two or four negative correction terms. The affine permutations of the spectral basis act transitively on the peaks: the affine map sending (0) to (b_0) and the axes to (b_1,\ldots,b_7) sends the all-ones peak to (b_1+\cdots+b_7), i.e. the all-ones point plus (b_0). Transporting the signed row preserves each peak's negative count. Make the designated peak have minimum negative count. If it has four, all eight peak counts must be four. The replay exhausts both cases for every possible number (0\le j\le6) of occupied paired positions.

In each case normalize the negative sites by axis permutations. The remaining stabilizer contains all permutations within a class of axes with identical incidences in the already fixed sites. Take the lexicographically least sorted positive pairs of site indices, then the least sorted positive unpaired sites, under this action. A chosen site's ones must then occupy the lowest available coordinate indices within each remaining class: otherwise a stabilizing swap would decrease the sorted tuple while preserving its fixed prefix. Split classes by agreement at each accepted site. This only removes symmetric placements.

For the opposite means, an occupied pair changes the baseline coefficient by 4 and an ordinary loss changes it by 2. Hence modulo 4 their contributions are respectively zero and twice the ordinary loss count, independent of signs. All admissible signed means are 2 modulo 4. If there are (b) blank paired sites and (L) ordinary losses, the sum of the (b) signed blank characters at a representative frequency (y) must equal (mathrm{root}(y)-2-2L) modulo 4. This determines the parity of the blank negative count as a function of (y), which must be affine; its slope fixes the projected XOR of the blank sites. The last blank is then forced by XOR, because projection along the leading radical coordinate is injective on the fixed opposite support. The final cut search still checks every radical mean and the occupancy interval.

The 14 exact replay groups give 3,287,945 scalar placements, 2,830,858 rank-six phases and 55,027 signed pin passes. There are 34,515 necessary opposite mean checks across the possible total pair counts. None survives.

## Ten corrections on deficient sides

The local phase and Parseval screen leaves the rank-six normalized one-extra-site cases printed by the flag-bank script. The weight-112 row has at most 16 centered zeros, fewer than the required (2k+2(112-103)/3=26). Direct character sums give at most 32 centered zeros on a Walsh support hyperplane for the weight-88 shapes, and 30 for the weight-94 shapes. Correlation therefore needs (p\le5) and (p\le4), respectively; (j\le p). For weights 76 and 82 we allow all (j\le7).

The two-slot coset projection and signed lift are as in the [eight-correction replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md), now using both the half-XOR and the exact normal-form phase flags. Their aggregate checks are:

| Centered weight | Groups | Projected rows | Scalar | Rank six | Pins |
|---:|---:|---:|---:|---:|---:|
|76|16|48600|164196|144036|0|
|82|16|1621296|4980459|3881097|6912|
|88|12|0|0|0|0|
|94|10|0|0|0|0|

Only the weight-82 shapes at (j=1) achieve the requisite opposite correlation, and only for (p=1,2). Exact means exclude all 13,824 checks.

## Replay

Run from `exploratory/` with assertions enabled:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-full-peak-means-stabilizer.cpp -o /tmp/rm9-size8-k11
for j in {0..6}; do /tmp/rm9-size8-k11 11 "$j"; done

g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-means.cpp -o /tmp/rm9-size8-k10
python3 rank-eight-d160-w17-size8-r6-flag-bank.py 10 |
  while read -r mode e w sig b v; do
    case "$w" in 76|82) cap=7;; 88) cap=5;; 94) cap=4;; 112) continue;; *) exit 1;; esac
    for j in $(seq 0 "$cap"); do
      if [ "$mode" = flag ]; then
        /tmp/rm9-size8-k10 10 "$j" "$e" "$w" "$sig" "$b" "$v"
      else
        /tmp/rm9-size8-k10 10 "$j" "$e" "$w" "$sig"
      fi
    done
  done
```

The lower-rank branches were [excluded separately](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-RANK.md). The distance cap is unchanged.
