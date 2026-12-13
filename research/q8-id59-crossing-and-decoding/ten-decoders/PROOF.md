# Complete ten-case facet decoding for marker 59

This closes only marker 59 in the mixed E41 W16/B12 5/7 focal-c9
slice. The independently replayed crossing quotient, archive SHA256
103360b0da9c69e3229e5f556e0144a33b4bb376f9e954bb44bc5862fa6d2f1b,
accounts for all 78,456 expanded raw permutations after the previously
proved (3,2,2) exclusion. Ten crossing representatives lift to all 144
eligible crossings. Their exact edge lists are in crossings.log.
They are decoded as ID59 with its own ordered facet labels; equal
aggregate crossing counts do not transfer the ID55 result.

Let D=dC be the XOR of the two facet square sets, which must
have exactly u=(32−|D|)/2 common squares. Thus F0 (the lower
facet square set) is determined by an arbitrary subset of D
and exactly u outside squares, with upper facet F0 XOR D.
Every legal F0 satisfies the Q7 binary affine equations of the
earlier checked decoder (cocycle and diagonal-degree rows;
the ID82 decoder archive is
29c879fea5aae1187b8e835bfa3d036adb20d585264c69fcf3f89ca2839b988f).
The replay independently rebuilds all 672 columns by adding
literal six-face cube-row incidences and each vertex's incident
diagonal-degree rows. For every input a separate per-vertex checker
computes the target as the sum of lower-marker ball contributions,
indicator of all marker points and literal vertex crossing degree.

Quotient each outside column and the target by the span of the
D columns. An overlap can occur only if the u chosen outside
columns have XOR equal to the reduced target. The method for u=1
and 2 enumerates all distinct index tuples and checks against the
prior sparse decoder. The u=4 method caches every outside pair
and queries complement keys with i<j<k<l, the unique two-pair
split. Tiny direct controls check it against all four-subsets,
including positive, multiple and a deliberately capped case.
The guarded 220,000 pair records per input, 100 hits and inside
kernel dimension 10 are limits, not infeasibility tests.

All ten inputs are complete, all have zero inside kernel, and none
has an outside solution. Four u1 each exhaust 642 singletons;
five u2 each exhaust 207,046 pairs; one u4 uses 209,628 distinct
pair XOR keys with no compatible split. No cap fires. Consequently no
legal parity residual exists and by the crossing quotient this
rules out every crossing configuration of marker 59. No
terminal/cardinality solver or other marker search occurred.
