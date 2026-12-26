# Eight flips are impossible at rank-eight half-distance 162

This excludes eight flips in both remaining residue profiles for
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
Only ten flips remain at half-distance 162. This is a written proof
with exact finite checks, not a Lean proof or a result about the
unrestricted conjecture.

The [exact residual-code split](RANK-EIGHT-D162-EIGHT-FLIP-RESIDUAL-SPLIT.md)
forces one of two configurations: a smaller side of size 9 or 10 with
at most one collapsed pair, or a smaller side of size 11 with no collapsed
pair. We exclude all three sizes with their stated pair caps.

## Size nine

For full affine rank, the signed basis plus one extra point has an
absolute Walsh peak at least 36. It therefore needs at least six
correction sites. The local six-correction sign checks exclude k=6
even with the permitted pair; the new exact palette, sign pin and
opposite mean replay for k=7 and k=8 gives zero means in every one of
the twelve signed forms for each count.

For deficient rank only k=6,8 are possible. The
[six-circuit argument](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md#deficient-rank-with-six-corrections)
covers lower rank and the rank-five six-site case; the corresponding
[eight-circuit and two-plane phase pins](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-CIRCUIT-EXCLUSION.md#zero-xor-phase-replay)
cover rank five at k=8. Nonzero correction XOR would require rank six,
as it forces the integer Walsh row to be nonzero on an affine half.
For rank six the exact cut replay checks 54 rows at k=6 and 56 at k=8.
Two k=8 rows pass the upper correlation bound, with 13,608 correction
sets each, but neither has a matching opposite mean.

## Sizes ten and eleven

The same normal forms, opposite correlations and radical mean tests
apply. For size ten, one occupied paired correction at a centered
zero, if present, has either sign before the inverse pin and uses the
corresponding loss budget; the alternate pair in the opposite row
and a pair occupied in neither row are allowed. For size eleven all
sites are unpaired. Every full-rank row fails: 161 signed rows in size
ten (149 directly, 12 signed-affine equivalents), and 1,541 in size
eleven (1,262 directly, 279 signed-affine equivalents). Each equivalent
case was matched by an explicit affine map.

The deficient-rank test uses the same phase modes as the
[six-flip deficient check](RANK-EIGHT-D162-SIX-FLIP-DEFICIENT-SIDES-EXCLUDED.md),
with the corresponding count-dependent phase bit. At k=8 all flips
are on the small side and cannot pair; projected XOR zero leaves only
the rank-six eight-circuit after the necessary local pins. The surviving
phase differs from its reference by the entire six-hull indicator.
This follows from the cited eight-circuit inverse pin argument and
does not use the number of spectral sites on the hull. So in rank six
and size eleven, a zero-XOR flag other than the constant-one flag
may also be excluded before the projected replay.

| s | rank | k | Occupied small pairs | Signed prefilter rows |
|--:|--:|--:|--:|--:|
| 10 | 5 | 6 | 0 or 1 | 143 each |
| 10 | 6 | 6 | 0 or 1 | 181 each |
| 10 | 5 | 8 | 0 | 143 |
| 10 | 6 | 8 | 0 | 279 |
| 11 | 5 | 6 | 0 | 1,095 |
| 11 | 6 | 6 | 0 | 1,660 |
| 11 | 5 | 8 | 0 | 1,095 |
| 11 | 6 | 8 | 0 | 2,848 |

Every deficient row was excluded by a checked sign/mean test or
by the preceding exact circuit restriction. The last size-eleven
rank-six shelf has a 1,583-key complete prefix, 642 additional exact
rows and 623 rows covered by that restriction.

## Direct replay

Compile each listed C++ source with `c++ -O3 -std=c++20` and the
indicated executable name. A direct replay need not use the affine
equivalence acceleration.

```sh
c++ -O3 -std=c++20 rank-eight-d162-w8-full-s9-one-pair-means.cpp -o /tmp/full9
c++ -O3 -std=c++20 rank-eight-d162-w8-s9-r6-one-pair-means.cpp -o /tmp/def9
for k in 7 8; do for e in 2 3 4 5 6 7; do
  /tmp/full9 "$k" "$e" -1
  /tmp/full9 "$k" "$e" 1
done; done
python3 rank-eight-d162-w12-s9-r6-forms.py |
awk '$1<=8 && $2<=1 && $1+$2<=8' |
while read -r row; do /tmp/def9 $row; done

c++ -O3 -std=c++20 rank-eight-d162-w8-small-corr-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d162-w8-full-s10-s11-means.cpp -o /tmp/full
for e in 2 3; do
  /tmp/shapes "$e" 8 > "/tmp/full-$e.rows"
  /tmp/full "$e" 8 "$((21-e))" "$((3-e))" < "/tmp/full-$e.rows"
done

c++ -O3 -std=c++20 rank-eight-d162-w8-deficient-shapes.cpp -o /tmp/defshapes
c++ -O3 -std=c++20 rank-eight-d162-w8-deficient-means.cpp -o /tmp/def
for s in 10 11; do for r in 5 6; do for k in 6 8; do
  /tmp/defshapes "$r" "$s" "$k" > /tmp/def.rows
  while read -r row; do
    /tmp/def "$s" "$((11-s))" 0 $row
    if [ "$s,$k" = 10,6 ]; then /tmp/def 10 1 1 $row; fi
  done < /tmp/def.rows
done; done; done
```
