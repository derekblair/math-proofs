# Eleven-flip short sides have constrained affine ranks

**Audit correction (Dec 4):** The earlier opposite-mean replay used the wrong opposite centered weight for a total other than fifteen flips. The correct sum of the two centered weights is `128 + totalFlips − 3p`. Affected mean-based exclusions below have been withdrawn pending corrected replay. Local tests, correlation-only exclusions, and the affine-code arguments do not use that mistaken energy input. The fifteen-flip calculations are unchanged.

In the eleven-flip branch at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the [short-side reduction](RANK-EIGHT-D160-ELEVEN-FLIP-NINE-SITE-LOW-COUNTS.md) leaves a side of size nine or ten with at most two pairs, or size eleven with at most one. These are partial results, not a Lean proof.

## Ten corrections on a nine-site side

The deficient-rank twenty-group replay remains verified (it does not use the affected energy test). At full rank, weight 72 fails before the mean test and weight 90 fails the correlation bound; both are unchanged. The earlier weight-84 opposite-mean rejection is withdrawn pending corrected replay.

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
