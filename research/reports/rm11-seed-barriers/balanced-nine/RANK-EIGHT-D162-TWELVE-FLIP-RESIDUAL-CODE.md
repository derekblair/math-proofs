# A residual code forces a nine-site direction with at most one paired flip

In the twelve-flip case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
the [eight-site exclusion](RANK-EIGHT-D162-TWELVE-FLIP-EIGHT-SITE-EXCLUSION.md)
leaves eleven affine-code weight enumerators. Each has at
least 35 nine-site directions except one candidate, with
direction counts (31,140,84,0) at the smaller weights
9,10,11,12. The exceptional candidate is impossible.

Suppose a binary length-25 code C has that candidate
weight enumerator. Choose a codeword c of weight 9.
Puncture its support to get a code R of length 16. The
kernel is exactly {0,c}: a nonzero vector supported on
those nine positions must have weight at least 9 and
therefore equals c. Thus R has dimension eight. Its
coordinate functionals descend to the quotient by c
and remain nonzero and distinct, so R is projective.
It contains the all-one word.

For a residual word of weight b, the two preimages have
weights i,j with i+j=2b+9 and |i−j|≤9. The allowable
weight pairs are:
```text
 b     (i,j)
 0     (0,9)
 5     (9,10)
 6     (10,11)
 7     (9,14)
 8     (9,16), (10,15), (11,14)
 9     (11,16)
10     (14,15)
11     (15,16)
16     (16,25)
```
Let x,y,z be the residual counts at weights 5,6,7.
Complementation gives the counts at weights 11,10,9,
and the middle count is 254−2(x+y+z). The three
weight-8 pair counts are 30−x−z, 140−x−y and 84−y−z,
by comparing A9,A10,A11 in C. They are nonnegative.
The projective second moment of R gives
9x+4y+z=448. There are exactly 30 nonnegative
integer solutions subject to these count restrictions.
All 30 fail the nonnegative integral MacWilliams
coefficient at dual weight four.

Consequently there are at least 35 nine-site directions.
Each direction with two or more collapsed pairs uses at
least two of the 66 unordered flip pairs. At most 33
directions can use that many, so **at least two nine-site
directions have at most one collapsed pair**. It suffices
to attack such a direction. This does not exclude the
twelve-flip case and is not Lean-verified.

```sh
python3 rank-eight-d162-w12-length25-residual.py
```
