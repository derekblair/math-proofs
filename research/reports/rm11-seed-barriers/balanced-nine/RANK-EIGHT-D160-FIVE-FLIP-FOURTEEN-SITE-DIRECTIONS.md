# Five flips force 70 unpaired fourteen-site directions

This is a partial result for [Lou–Xu–Wang, Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), in the rank-eight half-distance-160 branch. It is not a solution to balanced nine-variable nonlinearity 242 and is not Lean-verified.

The [previous replay](RANK-EIGHT-D160-FIVE-SEVEN-FLIP-ELEVEN-SITE-EXCLUDED.md) forces the smaller side of every direction to have at least twelve sites when there are five flips. At zero collapsed pairs, the full-rank twelve-site signed bank has 80 unsigned and 592 signed shapes. The scalar/phase/moment screen leaves the following distinct groups at each local correction count. There is no count-zero group. The exact replay checks the unchanged opposite side of size 23 using the actual complement of the local correction count.

| Local count | Groups | Scalar placements | Rank-six phases | Opposite mean checks | Survivors |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 3 | 2 | 1 | 0 |
| 2 | 29 | 63 | 21 | 11 | 0 |
| 3 | 70 | 817 | 385 | 205 | 0 |
| 4 | 163 | 18,056 | 9,724 | 5,848 | 0 |
| 5 | 157 | 85,077 | 41,648 | 13,737 | 0 |

Thus every twelve-site direction spends at least one of the ten collapsed-pair budget. If `a_j` is the number of directions with smaller side of size `j`, then `a12<=10`. Imposing this extra necessary constraint in the exact length-35 MacWilliams enumeration leaves 13,335 of the 49,434 admissible weight enumerators of minimum size twelve. Over those remaining enumerators, the minimum of `a12+a13+a14` is **64**, so at least **54** of those 64 directions have zero pairs. Every such direction has size thirteen or fourteen, not twelve, and has full affine rank by the [short-direction rank reduction](RANK-EIGHT-D160-FEW-FLIPS-ZERO-PAIR-DIRECTIONS.md).

This stage does not rule out paired twelve-site directions. The next stage sharpens the result to fourteen sites.

## Reproduce

From this report directory:

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
g++ -O3 -std=c++20 rank-eight-d160-few-flip-size12-full.cpp -o /tmp/rm9-few-s12
python3 rank-eight-d160-basis-only-relation-bank.py 12 7 |
  W9_TOTAL=5 python3 rank-eight-d160-few-flip-zero-pair-screen.py 12 7 |
  awk '{print 5,$1,$4,$6,$7,$8,$9,$10,$11,$12,$13,$3}' |
  sort -u >/tmp/rm9-five-s12.manifest
sha256sum /tmp/rm9-five-s12.manifest
while read -r t s k a b c d e f g h w; do
  /tmp/rm9-few-s12 "$t" "$k" "$a" "$b" "$e" "$f" 0 "$c" "$g" "$d" "$h"
done </tmp/rm9-five-s12.manifest

g++ -O3 -std=c++20 rank-eight-d160-short-shelf-cap.cpp -o /tmp/rm9-shelf-cap
/tmp/rm9-shelf-cap 35 12 14 10 13
```

The 422-line manifest rebuilt independently from the bank and screen has SHA-256 `1698e93793a8d94d89417b91ff3c5147542c732475a7d697dee0acecb078db3b`. Every rebuilt key had an exact completed replay. Three extra checks from the broader earlier scalar bank are not included in the table.

The constrained MacWilliams run printed:

```
n=35 min-short=12 threshold=14 0:5035883 2:5035883 4:314744 6:78678 8:78678 10:78678 12:78678 14:78678 16:78678 18:78678 20:78678 22:78678 24:78678 26:78678 28:78678 30:78678 32:73940 34:49434 constrained=13335 combined-min=64 single-min=0 unpaired-min=54 individual-previous-min=-10 individual-top-min=-5 sample=10,1,53,134,55,2
```

## Thirteen-site replay and the final selected size

The thirteen-site signed bank has 241 unsigned and 3,405 signed shapes. The zero-pair scalar/phase/moment screen gives 2,080 distinct groups. The radical/XOR capacity bound excludes 440, leaving the following exact replays against the opposite side of size 22.

| Local count | Groups | Scalar placements | Rank-six phases | Opposite mean checks | Survivors |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 0 | 0 |
| 1 | 10 | 10 | 1 | 1 | 0 |
| 2 | 117 | 206 | 98 | 33 | 0 |
| 3 | 302 | 2,363 | 1,077 | 479 | 0 |
| 4 | 616 | 41,369 | 16,466 | 5,794 | 0 |
| 5 | 594 | 295,788 | 110,153 | 24,819 | 0 |

The last group (local count five, extras 39, 62, 63, 70 and 94 with signs −,+,+,−,+) also passes a disjoint replay of eight negative prefixes at zero positive corrections and eight positive-orbit residues at two positive corrections. The scalar placements, rank-six phases, signed pins and opposite mean checks agree exactly with the ordinary replay: 2,528, 2,050, 736 and 736. Other peak-positive counts have no eligible orbits.

Now twelve- and thirteen-site directions each spend at least one pair, so `a12+a13<=10`. With that bound 1,462 admissible weight enumerators remain; the minimum of `a12+a13+a14` is 65. Consequently **at least 55 fourteen-site directions have zero collapsed pairs** in the five-flip branch. This stage does not exclude paired directions of size twelve or thirteen, and it leaves the full-rank fourteen-site branch open.

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
g++ -O3 -std=c++20 rank-eight-d160-few-flip-size13-full.cpp -o /tmp/rm9-few-s13
python3 rank-eight-d160-basis-only-relation-bank.py 13 7 |
  W9_TOTAL=5 python3 rank-eight-d160-few-flip-zero-pair-screen.py 13 7 |
  python3 rank-eight-d160-few-larger-radical-screen.py 5 |
  awk '$NF>=0{print 5,$2,$4,$5,$9,$10,0,$6,$11,$7,$12,$8,$13,$3}' |
  sort -k2,2n -k14,14n | uniq >/tmp/rm9-five-s13.manifest
sha256sum /tmp/rm9-five-s13.manifest
while read -r t k a b e f cap c g d h ee ff w; do
  /tmp/rm9-few-s13 "$t" "$k" "$a" "$b" "$e" "$f" "$cap" "$c" "$g" "$d" "$h" "$ee" "$ff"
done </tmp/rm9-five-s13.manifest
/tmp/rm9-shelf-cap 35 12 14 10 14
```

The 1,640-line manifest has SHA-256 `89cef97161ea01e05921e952ec3f95de61283620456d4babedd17bbff6312a36`. The last constrained MacWilliams run printed:

```
n=35 min-short=12 threshold=14 0:5035883 2:5035883 4:314744 6:78678 8:78678 10:78678 12:78678 14:78678 16:78678 18:78678 20:78678 22:78678 24:78678 26:78678 28:78678 30:78678 32:73940 34:49434 constrained=1462 combined-min=65 single-min=56 unpaired-min=55 individual-previous-min=2147483647 individual-top-min=55 sample=9,0,56,137,53,0
```


## All paired twelve-site cases excluded

The full scalar/phase/moment screen, this time allowing all feasible pair counts, gives 367 distinct (signed shape, local count, exact pair count) groups for a positive pair count. The verified replay rejects all of them.

| Local count | Exact pairs | Groups | Opposite mean checks |
|---:|---:|---:|---:|
| 1 | 1 | 6 | 0 |
| 2 | 1 | 29 | 0 |
| 2 | 2 | 29 | 0 |
| 3 | 1 | 70 | 570 |
| 3 | 2 | 70 | 580 |
| 4 | 1 | 163 | 23,932 |

At five flips, every deficient side is already impossible because its local spectrum requires at least six corrections. The zero-pair and paired replays therefore imply minimum smaller-side size **thirteen**, and every thirteen-site direction still spends at least one pair. Rerunning the code enumeration with minimum thirteen and no more than ten thirteen-site directions leaves 207 of 1,103 admissible enumerators. The minimum of `a13+a14` is 80, so **at least 70 fourteen-site directions are unpaired**. The remaining proof obligation is still to exclude or realize the full-rank unpaired fourteen-site side.

```bash
# Use the same compiled binaries from the exploratory directory.
python3 rank-eight-d160-basis-only-relation-bank.py 12 7 |
  W9_TOTAL=5 python3 rank-eight-d160-few-flip-full-short-screen.py 12 7 |
  awk '{k=$4; cap=k; if (cap>5-k)cap=5-k;for(p=1;p<=cap;p++)print k,$6,$7,$8,$9,$10,$11,$12,$13,p}' |
  LC_ALL=C sort -u >/tmp/rm9-five-s12-paired.manifest
sha256sum /tmp/rm9-five-s12-paired.manifest
while read -r k a b c d e f g h occ; do
  R7_OCC="$occ" /tmp/rm9-few-s12 5 "$k" "$a" "$b" "$e" "$f" "$occ" "$c" "$g" "$d" "$h"
done </tmp/rm9-five-s12-paired.manifest
/tmp/rm9-shelf-cap 35 13 14 10 14
```

The paired manifest has SHA-256 `5b70c364c5ad5cf5d45fe252cebd317eeb43731098f8a7ce9150c35d90213adf`. The constrained replay printed:

```
n=35 min-short=13 threshold=14 0:186398 2:186398 4:11650 6:2924 8:2924 10:2924 12:2924 14:2924 16:2924 18:2924 20:2924 22:2924 24:2924 26:2924 28:2924 30:2924 32:2606 34:1103 constrained=207 combined-min=80 single-min=70 unpaired-min=70 individual-previous-min=2147483647 individual-top-min=70 sample=0,80,140,35,0
```
