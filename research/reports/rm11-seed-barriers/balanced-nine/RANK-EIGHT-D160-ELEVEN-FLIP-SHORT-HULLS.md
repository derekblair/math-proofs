# Eleven-flip short sides have constrained affine ranks

In the eleven-flip branch at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the [short-side reduction](RANK-EIGHT-D160-ELEVEN-FLIP-NINE-SITE-LOW-COUNTS.md) leaves a side of size nine or ten with at most two pairs, or size eleven with at most one. These are partial results, not a Lean proof.

## Ten corrections on a nine-site side

The [signed affine census](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md) supplies three full-rank shapes (negative extra masks 3, 15, 63) and ten rank-six templates and flags. The earlier deficient lower ranks do not survive the ten-correction scalar tests. The total flip budget leaves at most one pair. Use full-rank cuts or deficient quotient lifting and compute the opposite means with twenty occupied spectral sites.

| Weight or rank class | Groups | Scalar | Rank six after applicable early tests | Pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|84|1|23,259,564|1,462,504|3,744|5,760|
|90|1|4,539,240|0|0|0|
|72|1|0|0|0|0|
|Deficient|20|3,074,291|2,519,982|64,576|116,280|

All opposite checks fail. With the earlier counts excluded, any nine-site direction used in this reduction needs all eleven corrections, and has no pair.

## Ranks of ten- and eleven-site sides

The 29 spectral sites have no side smaller than nine, so every nonconstant character has absolute sum at most 11. For a short side of size s and its parallel opposite side, the paired extension inequalities yield |u|+|v|≤11. Let d be the codimension of the affine span of the short side inside its seven-dimensional hyperplane. The 2^d characters annihilating the difference span give |u|=s.

At s=10 the nineteen opposite sites give odd v, so every nontrivial quotient character has v=±1. Let q=2^d and a_i be the integer occupancies of its quotient cells. Parseval gives q sum a_i²−19²=q−1. If r is 19 modulo q, the integer minimum of the left-hand side is r(q−r). This follows by making the occupancies differ by at most one. For q≥2, odd r forces r(q−r)≥q−1, with equality only when r=1 or q−1. Hence q divides 18 or 20, so q≤4. The ten-site rank is at least five; the two possible deficient cell multisets are (9,10) and (4,5,5,5).

At s=11 the opposite side has 18 sites and v=0 on all nontrivial quotient characters. All quotient occupancies are equal, so q divides 18 and q≤2. The eleven-site rank is at least six, with the deficient opposite split 9+9. These conclusions do not require the selected direction to have zero pairs.

## The finite signed banks

An alternative normalization enumerates a signed affine configuration directly from its relation space rather than choosing raw point subsets. In dimension d' of the relation space, choose independent columns and normalize them to the d' unit vectors. Enumerate the multiset of all remaining columns. Require every nonzero row combination to have even weight at least four; this is equivalent to the presence of the all-ones word in the orthogonal code and the absence of duplicate affine points. Elementary row additions generate the general linear group, allowing exact multiset orbit enumeration. For each multiset, quotient its sign syndromes by the affine relation-basis stabilizer. Recover actual points from the orthogonal code with the all-ones word as the first coordinate, and choose the signs by a right inverse on the unit columns. The code checks the reconstructed affine relations and sign syndrome.

| Side size | Affine rank | Unsigned classes | Signed classes |
|---:|---:|---:|---:|
|10|5|12|61|
|10|6|14|58|
|10|7|9|27|
|11|6|30|195|
|11|7|24|111|

The direct enumerator also reproduces the six signed full-rank nine-site classes and 27 signed full-rank ten-site classes obtained from point subsets. These are template banks, not exclusions of the larger sides.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-eleven-full
for e in 3 15 63; do /tmp/rm9-eleven-full 11 10 "$e" -1 -1 0 1; done
g++ -O3 -std=c++20 rank-eight-d160-w11-size9-r6-means.cpp -o /tmp/rm9-eleven-def
python3 rank-eight-d160-w15-size9-signed-relation-orbits.py 6 10 |
while read -r r k w mode x y a b flag vec; do
  for j in 0 1; do
    if [ "$mode" = flag ]; then
      R6_TOTAL=11 R6_MAXP=1 /tmp/rm9-eleven-def 10 "$j" "$x" "$y" "$w" "$a" "$b" "$flag" "$vec"
    else
      R6_TOTAL=11 R6_MAXP=1 /tmp/rm9-eleven-def 10 "$j" "$x" "$y" "$w" "$a" "$b"
    fi
  done
done
for pair in '10 5' '10 6' '10 7' '11 6' '11 7'; do
  python3 rank-eight-d160-signed-relation-direct.py $pair
done
```
