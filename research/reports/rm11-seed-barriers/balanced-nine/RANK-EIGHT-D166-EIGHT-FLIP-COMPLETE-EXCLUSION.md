# Eight flips are impossible at d=166

This finishes the eight-flip branch in both remaining
rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It does not exclude half-distance 166: flip counts 10, 12,
14 and 16 remain there. No full result or Lean verification
is claimed.

The [rank-six affine circuit proof](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-CIRCUIT-EXCLUSION.md)
and the preceding exclusions dispose of ranks three, six
and seven. We extend the [uniform small-side bound](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-FOUR-SIX-EXCLUSION.md)
to account for two or more collapsed pairs, then deal with
the XOR-zero cases of ranks four and five.

## Two, three or four collapsed pairs

A direction collapsing p pairs has at most 8−p occupied
correction slots and at most p paired slots. A full-rank
spectral side of size at most eight is an affine basis, with
A=27 on the standard frequency peak basis. For p≥2 it has
at most six correction terms, so T must equal 3 at each peak.
Three terms cannot do that, and previous replays exclude
five terms with at most one occupied paired slot. With five
terms exactly one is negative at the initial peak y=127.
At each coordinate the number of negative terms must stay
one after toggling that coordinate. Thus the four initially
positive sites have disjoint bit supports and the negative
site is their union.

An unpaired positive has Hamming weight two or three, an
unpaired negative zero, five or six. An occupied paired
site has a=0, so its weight is one, four or seven.
If two occupied paired slots are both positive, disjointness
and the admissible weight of the negative union require
positive weights 1,1,2,2. If exactly one of the two is
positive, the other is the negative union, and the weights
are 1,2,2,2. If there are three occupied paired slots, three
positives give weights 1,1,1,2 or 1,1,1,3; two positives
and the paired negative give 1,1,2,3. Four collapsed pairs
leave at most four terms and cannot reach the required
peak basis. Permuting the seven axes reduces the five
weight patterns above to the five displayed cases in the
replay. For two paired slots the reconstructed W vanishes
at the paired slots, so a bent extension cannot give the
same specified sign at both outer lifts. For three paired
slots the pointwise magnitude test already fails.

For a deficient side, the only new possible correction
count is six (at most four implies full rank, and odd counts
forbid zeros of A). With two occupied paired slots and six
independent projected corrections, the earlier six-term
half-row join allows exactly two zero sites of a and requires
the other four signed inverse corrections to match. None
of the 216 size-eight pointwise affine-phase joins meets
that sign condition. Size seven exceeds the cap as before.
If the six correction locations have rank at most three,
the low-rank lemma applies; if their unique dependence
has length six, the phase proof for the six-circuit applies.
For a plane and two exterior points, denote their difference
by t. If exactly one exterior point is paired, invariance
of a up to sign along t forces zero at the other, impossible.
Otherwise the zero half of A is normal to t. On it the two
exterior terms project to the same site. Even if they add
rather than cancel, the projected four plane sites together
with that fifth site have affine rank at most three; their
weighted signed transform determines σ up to an affine sign
on the zero half. This contradicts its polar rank at least
four on that half. The argument does not require the exterior
coefficients to match when they are both paired.

Consequently all directions with at least one collapsed pair
have both spectral sides of size at least nine. The previous
uniform bound covers unpaired directions of nonzero projected
XOR. If the full flip set has nonzero XOR there is only one
possible exception, its XOR direction, and the code moments
already exclude that case.

## The XOR-zero projections of ranks four and five

An unpaired projection with zero XOR and eight corrections
can be deficient only in the odd-sign case. Use the
[zero-XOR phase](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-CIRCUIT-EXCLUSION.md)
q0=bit1(n) and let q be the actual phase of σ. On the
complement of the proper spectral hull we have q=q0, so
q−q0 has polar rank at most two: it is zero, an indicator
of a codimension-two affine flat, or a hyperplane indicator
times an affine function. This follows by factoring the
Boolean polynomial by the defining affine coordinate
indicators.

A projected set of rank at most three is handled already
by the low-rank half-row lemma. In rank five every eight-point
XOR-zero set is a union of two disjoint affine planes of
combined rank five; the finite affine-basis screen verifies
this. That case has no phase lift by the earlier zero-XOR
replay. In rank four the same screen verifies that every
XOR-zero set has a nonzero period v. The polar matrix of q0
is the sum of x x^T over the eight spatial positions x:
the cross terms in bit1(n)=sum_{i<j} n_i n_j simplify to
this expression because the total XOR is zero. The constant
sign choices do not affect the polar form. Group the eight
points into pairs {x,x+v}. Their contributions sum to
u v^T+v u^T with u the XOR of four representatives (the
four copies of v v^T cancel). Thus q0 has polar rank at most
two. Adding q−q0 gives rank at most four, contradicting the
required six.

This disposes of every unpaired direction for an XOR-zero
flip set of rank four or five, and therefore of the remaining
eight-flip shapes by the 23-point code contradiction.

Replays:
```sh
python3 rank-eight-d166-eight-low-rank-replay.py
c++ -std=c++20 -O3 rank-eight-d166-six-corrections-one-paired.cpp -o /tmp/six-paired
/tmp/six-paired 1
/tmp/six-paired 2
```
