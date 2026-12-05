# Four flips at rank-eight half-distance 166 are impossible

At d=166 and w=4, m=27. This excludes the four-flip branch
in both rank-eight quadratic types of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The whole rank-eight profiles are not settled. No Lean claim.

## Every side has at least ten points

The four flip points project into affine dimension at most
three in every hyperplane cut. The
[integer half-row lemma](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md)
therefore forces each ternary side to have full affine rank
seven. Write A for its centered inverse's integer transform,
T for the transform of its correction, and use 2A−6T=σ b
with b in {12,−4,−20,−36}.

A nine-point side would have integer peak at least 36 in A,
exceeding the cap 18+3·4=30. An eight-point side has an affine
basis of integer peaks of magnitude 27. With at most four
correction terms, the allowed magnitudes force |T|=3 at
each peak. This requires a three-term correction, whose
magnitude-three locus is a proper affine flat: all three
characters must align. It cannot contain the peak basis.
Thus there are no sides of size eight or nine.

## Ten points cannot occur on a transverse cut

Consider a spatial pairing direction outside the direction
span of the flip set (dimension at most three). All four flips
are unpaired and can be put in the same truth slice, so the
two correction supports partition the flips. At a location
with a nonzero correction its sign is both the bent-dual
sign epsilon and the centered half-row sign a at that
location, by the [two-flip extension argument](RANK-EIGHT-D166-TWO-FLIP-EXCLUSION.md).
The zero- and one-term corrections already fail the scalar
test on all 300 normalized ten-point half-rows. The same
normal forms are used here for two, three or four terms.

We can enumerate all correction supports using a further
exact constraint. Since all allowed b/2 are 2 modulo four
up to sign, the integer transform A−3T is constant modulo
four. The linear term modulo four of the Walsh transform
of a ternary word encodes the XOR of its support points:
each signed term reduces modulo four to its constant
minus twice its Boolean linear part. It follows that the
correction support XOR equals the XOR of supp(a).
The checker enumerates the first k−1 of k distinct support
points in increasing order and obtains the last from this
XOR condition. A correction is only tried at nonzero
positions of a and with its sign.

Pointwise magnitudes give 288, 0, and 16,776 joins for
k=2,3,4. Recovering the sign σ on the side leaves 144, 0,
and 11,592 quadratic signs of rank six. The checker then
runs every nondegenerate bent extension of these signs
and checks its dual values at the proposed correction sites.
None of the 18,432 two-term or 1,483,776 four-term extensions
matches the required correction signs. This excludes a
ten-point side on every transverse cut. All tests are exact
integer transforms or binary linear algebra.

## The binary code cannot have so few ten-words

At most seven nonzero directions are in the affine direction
span of F. Hence the binary affine evaluation code on the
27 distinct low frequencies has smaller side weights
10,11,12,13, and at most seven directions with weight ten.
The two constant codewords are excluded from this count.
As in the [earlier moment argument](RANK-EIGHT-D168-ONE-THREE-FLIP-EXCLUSION.md),
the counts sum to 255 and their squared signed imbalances
sum to 256·27−27². The normalized even dual moments must
all be nonnegative integers. The exact replay exhausts all
allowed counts and none satisfies those requirements.

```sh
python3 rank-eight-d166-four-flip-code.py
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d166-four-flip-unpaired.cpp -o /tmp/d166-four
/tmp/d166-four
```
