# Direct chart representatives when the zero stabilizer is trivial

Fix canonical packet labels for a packet partition certified to have
zero stabilizer one. Its compatible plane permutations form the
Klein four subgroup fixing the three complementary type pairs.
This subgroup acts on the ordered grids by flipping an even
number of the three row/column orientations. Each grid freely
pairs with its transpose because its two partitions are distinct.
Thus for one triple of *unordered* grids, the only invariant of the
ordered chart is the parity of the three orientation bits. Emit two
charts: choose each smaller ordering for the even one, and transpose
only the last packet for the odd one. These are also the lexicographically
least ordered tuples in their respective orientation classes.
This construction takes no zero-group loop and does not visit
four redundant orientations. It presupposes exact upstream
packet-stabilizer classification.

The standalone control directly reproduces every representative
ordinal from explicit full orbit enumeration for 26 historical
trivial-stabilizer sample packets (532 chart orbit representatives).
The control also checks each sample is actually trivial by full
zero orbit enumeration. The sample does not estimate a projection
or affine success rate and no broad affine run is claimed.

Replay: node trivial-generator-control.js | diff -u TRIVIAL.log -
and Lean 4.27: lean TrivialParity.lean | diff -u TRIVIAL-LEAN.log -
with pipefail. Lean checks the finite even-flip orbit identity,
not the entire incidence proof.

[Prior canonical chart census](https://github.com/derekblair/math-proofs/pull/165).
