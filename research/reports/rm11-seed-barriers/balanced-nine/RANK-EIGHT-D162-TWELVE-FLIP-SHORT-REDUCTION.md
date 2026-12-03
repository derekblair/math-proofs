# Twelve flips at distance 162: no side shorter than eight

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
this reduces the twelve-flip case at half-distance 162.
It also excludes two classes of deficient eight-site sides.
It does not settle the twelve-flip case and is not Lean-verified.

With twelve flips the ternary support has 25 sites.
The [earlier short-side classification](RANK-EIGHT-D162-SIXTEEN-FLIPS-EXCLUDED.md)
forbids a side of size at most seven unless it has at least
twelve corrections. At k=12, the rank-five six-site shape
fails the existing local check with zero occupied pairs.
The only other possibility is the seven-site rank-six
affine basis with nonzero correction XOR and centered
weight 86. With k=12 all corrections are unpaired, so its
opposite side has 18 spectral sites, no corrections and
centered weight 54. The Walsh correlation identity requires
24 across the opposite Walsh support.

The local seven-site replay has 528,360 projected rows.
Testing signed lifts up to affine shear gives 3,288,738
scalar rows, 2,738,018 rank-six phases, and 13,440
necessary sign-pin matches. All 13,440 have upper correlation
12, below the required 24. The replay below uses the older
fourteen-total-flip budget for this same local shape and
prints the identical upper correlation 12. The required bound
for the present twelve-flip case is stronger.

## Two deficient eight-site exclusions

For the [flipped rank-five case](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-FLIPPED-EXCLUSION.md),
the only missing local checks at twelve total flips are
k=10 with two occupied paired positions at centered
weight 76 or 100, and k=12 with no occupied pair at
weight 100. The respective 13, 5 and 5 normalized signed
forms all have zero projected correction rows.

For rank six, zero correction XOR, and k=12, the
[affine-flag classification](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-ALL-CORRECTIONS.md)
gives two signed shapes at weight 88, two at weight 76,
and one at weight 112. The weight-88 and weight-112
local replays have no unpaired sign-pin passes. For
weight 76 the opposite has 17 spectral sites, no corrections
and weight 64, requiring correlation 18. Each signed shape
has 29,760 sign-pin passes, of which 16,080 reach
correlation 18. All such cases fail the opposite radical
mean test: the palette permits radical means only in
{6,2,−2,−6,−10,−14,−18}, and checking the possible signs on
the support of the opposite Walsh phase leaves zero rows.

```sh
c++ -O3 -std=c++20 rank-eight-d162-w14-r6-seven-projected-budget.cpp -o /tmp/w12-seven
/tmp/w12-seven 12 0 0 86 1
c++ -O3 -std=c++20 rank-eight-d162-w14-size8-flipped-paired.cpp -o /tmp/w12-flipped
python3 rank-eight-d162-w12-flipped-size8-extra-forms.py | while read -r row; do /tmp/w12-flipped $row || exit; done
c++ -O3 -std=c++20 rank-eight-d162-w14-size8-r6-zero-xor.cpp -o /tmp/w12-r6-zero
for row in '2 88 1 60' '3 88 0 7' '6 112 1 0'; do /tmp/w12-r6-zero 12 0 $row || exit; done
c++ -O3 -std=c++20 rank-eight-d162-w12-size8-r6-zero-budget.cpp -o /tmp/w12-r6-budget
/tmp/w12-r6-budget 12 0 4 76 0 48
/tmp/w12-r6-budget 12 0 5 76 1 31
```
