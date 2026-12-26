# Deficient nine-site directions cannot use ten corrections

This is an exact partial result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It applies with 15 total flips, or with 13 total flips and at most one collapsed pair. It does not eliminate the full-rank ten-correction cases or provide a Lean proof.

The [signed affine census](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md), run at ten corrections, gives no rank-five types, and the earlier low-rank palette screens already remove smaller ranks. Ten rank-six signed templates and flags remain. Use exact quotient occupancy and two-fiber phase cuts, followed by polar rank, signed pins and the opposite mean search. The opposite side has 18 or 16 occupied spectral sites according to the total flip count, and the total-pair caps are respectively one and five.

At 15 total flips, the one heavier case has weight 72, positive extras 15 and 51, flag 1/0 and no occupied paired correction. The 1,296 explicit affine maps of its all-positive signed support map a quotient multiset to another one via the transpose spatial action and its sign character. The verifier checks all induced maps against the centered inverse. Use one orbit representative per projected multiplicity multiset; then search all allowed lifts of that representative. The 260,226 projected multisets compress to 260, with 53 signed pins and 212 opposite checks.

| Total flips | Enumeration | Groups | Projected | Scalar | Rank six | Pins | Opposite means rejected |
|---:|:---|---:|---:|---:|---:|---:|---:|
|13|ordinary|20|953,416|3,074,291|2,519,982|64,576|126,424|
|15|ordinary|59|9,688,219|27,226,064|21,058,244|10,422|27,918|
|15|orbit|1|260|840|652|53|212|

All opposite tests fail. Consequently a remaining nine-site direction with exactly ten corrections has full affine rank.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w13-size9-r6-means.cpp -o /tmp/rm9-def-ten
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r6-k10-orbits.cpp -o /tmp/rm9-def-ten-orbit
for total in 13 15; do
  cap=1; [ "$total" = 13 ] || cap=5
  python3 rank-eight-d160-w15-size9-signed-relation-orbits.py 6 10 |
  while read -r r k w mode x y a b flag vec; do
    for j in $(seq 0 "$cap"); do
      if [ "$total-$w-$j" = 15-72-0 ]; then
        R6_TOTAL=15 R6_MAXP=5 /tmp/rm9-def-ten-orbit 10 0 15 51 72 1 1 1 0
      elif [ "$mode" = flag ]; then
        R6_TOTAL="$total" R6_MAXP="$cap" /tmp/rm9-def-ten "$k" "$j" "$x" "$y" "$w" "$a" "$b" "$flag" "$vec"
      else
        R6_TOTAL="$total" R6_MAXP="$cap" /tmp/rm9-def-ten "$k" "$j" "$x" "$y" "$w" "$a" "$b"
      fi
    done
  done
done
```
