# Ten-site sides have full affine rank in the thirteen-flip branch

At half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), thirteen flips [force a nine- or ten-site side with at most one collapsed pair](RANK-EIGHT-D160-THIRTEEN-FLIP-SIZE8-EXCLUDED.md). This is a partial exact result, not a Lean proof.

## The ten-site rank constraint

No direction has a side with at most eight of the 27 spectral sites, so every nonconstant character on the sites has imbalance at most 9. Fix a split into ten and seventeen sites. On any nonconstant character restricted to the parallel hyperplanes, let u and v be its character sums on the two sides. The two extensions have sums u+v and u−v. Thus |u|+|v|≤9. The side with seventeen sites gives odd v and hence |v|≥1. If the ten-site side failed to span its seven-dimensional affine hyperplane, some nonconstant character on that hyperplane would be constant on its ten sites, giving |u|=10. This proves full rank.

If there is no nine-site side either, replace the cap 9 by 7. No nonconstant character can then split the ten-site side one versus nine, which would give |u|=8. Equivalently, none of the ten columns of its two-dimensional affine relation matrix is zero: a zero column is a point whose deletion drops affine rank, and then a linear-affine form in the hyperplane separates that point from the other nine. Each relation has even weight, so the three nonzero column multiplicities have equal parity. Their total is even, so all are even. The relation space has dimension two and each nonzero relation has weight at least four (the sites are distinct). The only sorted multiplicities are (0,4,6), (2,2,6), and (2,4,4). The replay below also allows zero columns, so it does not assume away a nine-site side elsewhere.

## A deficient nine-site side forces a three-direction split

For a 9/18 split, the same two-extension inequality has cap 9. Let L be the span of the differences of the nine sites, inside the seven-dimensional hyperplane. Each nonzero character on the quotient by L is constant on the nine-site affine span, so its absolute left sum is 9 and its right sum must be zero. Fourier inversion on that quotient makes the right-side occupancies all equal. In particular 2^(7−dim L) divides 18. Thus every nine-site side has affine rank at least six.

If the rank is exactly six, the nine sites lie in one affine codimension-two coset, the parallel coset on the same side is empty, and the other eighteen sites split 9+9 across the other two cosets. Each of the three nonzero directions in the annihilator of L consequently gives a 9/18 split, with the same nine sites on the small side. This is a constraint on the spectral sites; by itself it does not imply that each of those three directions has at most one collapsed flip pair.

## Signed templates and exact screens

Normalize an affine basis of eight sites to 0 and the seven unit vectors, with positive signs. Up to affine maps and multiplication by a sign character, the relation's column multiset and sign syndrome suffice. The verifier constructs the invertible affine map and sign character for every discarded raw template, checking every point and sign. It leaves six signed classes at size nine and 27 at size ten.

Let a be the centered spatial inverse, A its Walsh sum, f the signed correction row, T its Walsh sum, and k its support size. In the scalar predicate 2A−6T belongs to a signed copy of {12,−4,−20,−36}; therefore A−3T is 2 modulo four. Comparing each frequency with zero forces the two support XORs to agree. The sign of a scalar value is determined by its residue modulo 16. For the prescribed affine parity of the negative count n(y), the sign bit differs from the baseline bit by binom(n(y),2) modulo two. The latter is a quadratic polynomial because n(y) is a sum of affine bits. A nonquadratic baseline is therefore impossible. Also require the exact moments sum T²=128k, sum T=128f(0), and interval feasibility of sum AT=128(k−j) with j≤1 paired corrections. The first two moments are checked jointly with an integer bitset dynamic program.

The screen leaves 17 necessary size-nine template/count entries and 130 size-ten entries. No full-rank size-nine entry has fewer than six corrections. No size-ten entry has fewer than two. None of the retained entries is claimed realizable.

## Nine-site counts through nine

The earlier [low-count](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-LOW-COUNTS.md) and [eight-count](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-EIGHT.md) deficient-rank local exclusions transfer because the scalar, rank and sign-pin conditions are unchanged. The exceptional eight-correction weight-72 circuit has 14 signed-pin orbits; recomputing the opposite means for p=0,1 with 18 opposite occupied sites rejects all 28.

At full rank the new opposite-size replays give:

| Count | Centered weight | Scalar | Rank six | Pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|6|84|44,280|44,280|0|0|
|7|81|337,140|269,820|24,840|49,320|
|8|84|1,420,767|1,226,835|28,008|24,984|
|8|90|0|0|0|0|
|9|81|4,307,112|3,582,360|130,272|91,584|
|9|87|2,652,480|2,203,200|133,920|25,920|

At count nine the two templates have full affine rank, with positive extra mask 15 or 3. All 117,504 opposite mean checks at that count fail.

## Ten-site counts through nine

With one collapsed pair allowed and 17 sites on the opposite side, exhaustive exact cardinality cuts, phase rank, signed pins, and opposite radical means reject every screened template through nine corrections. The search deduplicates selected positive corrections by permuting coordinates within classes preserving both extra masks and the peak. Once at most two negative corrections remain, the required support XOR determines the last point from the first. Both steps preserve all feasible rows up to the stated symmetry.

| Count | Template groups | Scalar | Rank six | Pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|2|3|16|12|0|0|
|3|5|0|0|0|0|
|4|7|1,968|1,038|0|0|
|5|10|4,603|3,273|396|792|
|6|13|186,285|144,724|7,022|11,070|
|7|11|483,624|409,839|22,123|32,164|

|8|15|7,420,668|6,163,091|424,535|402,475|

|9|12|21,912,847|18,382,811|1,066,319|740,159|

The short-side choice can therefore be restricted to size nine with at least eleven corrections (by the [ten-correction exclusion](RANK-EIGHT-D160-THIRTEEN-FLIP-NINE-SITE-TEN.md)), or size ten with at least ten corrections, in both cases with at most one pair.

```bash
cd exploratory
python3 rank-eight-d160-w13-full-nine-ten-screen.py 9 10
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-cuts.cpp -o /tmp/rm9-short-cuts
/tmp/rm9-short-cuts 13 6 3 -1 -1 0 1
/tmp/rm9-short-cuts 13 7 15 -1 1 0 1
/tmp/rm9-short-cuts 13 8 3 -1 -1 0 1
/tmp/rm9-short-cuts 13 8 15 -1 -1 0 1
/tmp/rm9-short-cuts 13 9 15 -1 1 0 1
/tmp/rm9-short-cuts 13 9 3 -1 1 0 1
g++ -O3 -std=c++20 rank-eight-d160-w13-size9-r6-k8-circuit.cpp -o /tmp/rm9-short-circuit
R6_TOTAL=13 R6_MAXP=1 /tmp/rm9-short-circuit 8 0 15 51 72 1 1 1 0
python3 rank-eight-d160-w13-full-nine-ten-screen.py 10 |
  awk '$3 <= 9 {print $3,$4,$5,$6,$7}' |
  sort -u | while read -r k x y a b; do
    /tmp/rm9-short-cuts 13 "$k" "$x" "$y" "$a" "$b" 1
  done
```
