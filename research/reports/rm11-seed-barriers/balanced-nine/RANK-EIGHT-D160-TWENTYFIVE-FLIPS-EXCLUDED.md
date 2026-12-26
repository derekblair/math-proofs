# Twenty-five flips are impossible at half-distance 160

This excludes the largest possible flip count in both remaining
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It is an exact computer-assisted partial result, not Lean verification.

At distance 160 there are 96 deletions, so m+w=40 by the scalar
identity. The ternary spectral support has odd size m>=15 and full
affine rank eight. Thus the flip count is odd and at most 25.
At w=25 we have m=15. The same small-side arguments as at
[distance 164](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md)
exclude any side of size at most four with at most sixteen
corrections, independently of the total flip count. The only
remaining smaller-side counts at those sizes are k=18,20,22,24.
The correction XOR is zero, the hull rank is at most three,
and the reference quadratic phase is unchanged.

As in the [distance-162 high-flip calculation](RANK-EIGHT-D162-TWENTY-TWENTYTWO-FLIPS-EXCLUDED.md),
write a_j for the number of frequencies with |T|=j. The congruence
restricts j to 2 mod 4; at k=24 the largest is still 22. The same
Parseval identity and signed Walsh moment yield
`a6+3a10+6a14+10a18+15a22=4k-16` and
`B=2k-24-2(a10+a14)-6(a18+a22)` where B counts occupied
correction sites in the Walsh support. The correction affine
span contains the entire Walsh support, so its rank is at least
six. At rank six B=k; at rank seven B>=4 by the earlier evenness
and XOR argument. The small-shape replay uses these conditions,
including the rank-six equality at k=24, and exact permitted
|A| for each j. It excludes sizes one and three and leaves
only size four (or, for k>=20, size two) among sizes through four.
In particular rank six of the correction span never survives.

The affine evaluation code therefore has smaller nonconstant
weights in {2,4,5,6,7}. The exact second moment and nonnegative
integral dual coefficients give 201 candidate weight distributions.
Each has at least two directions of smaller weight four. Thus it
suffices to consider a size-four side, even though a size-two
direction was not excluded locally.

The spectral rank-two flat has centered spatial weight 32 and
requires at least two occupied pairs, since otherwise its
correction sites cannot span affine rank seven. This gives only
eleven-site opposite weights at least 100 and counts at most five.
All have full affine rank and no scalar rows. The remaining
small shape is the affine rank-three basis, of centered weight 80.
Its support is a union of five cosets of a four-dimensional period.
Every opposite centered zero outside those five cosets uses a
collapsed pair. Enumerating the 11,811 four-dimensional periods
gives the following exact lower bounds on the number of opposite
zeros outside any five period cosets, for all scalar-prefilter
opposite rows:

| Opposite count | Opposite weight | Prefilter rows | Minimum outside | Allowed pairs |
|--:|--:|--:|--:|--:|
| 3 | 73 | 9 | 8 | 0 |
| 4 | 70 | 10 | 10 | 1 |
| 5 | 67 | 8 | 11 | 2 |
| 5 | 73 | 9 | 8 | 0 |
| 6 | 70 | 16 | 10 | 1 |
| 7 | 73 | 21 | 8 | 0 |

All other full-rank opposite targets have no scalar rows.
The only target with a possibly deficient opposite side is
k'=6 at weight 70 and one collapsed pair. Rank five would
have weight divisible by four, and rank below five is excluded
by the six-circuit argument. Rank six has 56 signed phase rows,
tested with zero and one occupied paired site, with zero
inverse sign pins in all 112 results. This concludes w=25.

## Reproduction

Use `rank-eight-d160-small-code-shelves.py` and
`rank-eight-d160-high-flips-small-shapes.py` for the code and
shape restrictions. The following target list is the size-eleven
part of the w=25 shape output, after requiring at least two
occupied pairs for the weight-32 flat.

```sh
cat > /tmp/targets <<'END'
0 52
0 58
0 64
0 70
0 100
0 106
0 112
1 55
1 61
1 67
1 73
1 103
1 109
1 115
2 58
2 64
2 70
2 106
2 112
3 61
3 67
3 73
3 109
3 115
4 64
4 70
4 112
5 67
5 73
5 115
6 70
7 73
END
c++ -O3 -std=c++20 rank-eight-d160-opp-target-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d160-small4-opposite-zero-geometry.cpp -o /tmp/geometry
/tmp/shapes 3 7 /tmp/targets | /tmp/geometry

c++ -O3 -std=c++20 rank-eight-d162-w8-deficient-shapes.cpp -o /tmp/defshapes
c++ -O3 -std=c++20 rank-eight-d162-w8-deficient-means.cpp -o /tmp/def
/tmp/defshapes 6 11 6 | awk '$3==70' |
while read -r row; do
  /tmp/def 11 1 0 $row
  /tmp/def 11 1 1 $row
done
```

Only the pin count is used in the last test. The opposite-budget
parameter internal to that checker belongs to its original branch
and is not needed here.
