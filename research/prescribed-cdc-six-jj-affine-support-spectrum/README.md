# A cap-free affine support rule for disjoint J/J

One of several exact positive mechanisms for the remaining six-mark
flow problem. It does not claim every disjoint-omission quartet meets
its sufficient conditions. It is independent of the ordinary
five-leaf stencil restriction.

An affine line option in an old normalized arm is a complete translate
of all even selections of a single fixed nonzero palette direction d
on a support U of original labels. Its other coordinates are fixed.
Presence is checked by testing every allowed even displacement against
the actual profile mask for some anchor. To infer presence in a larger
physical profile it suffices to find such a complete line in any of its
verified lower profiles.

At the two ends, put the four raw arm loads in order A,B and C,D.
As in the opposite-arm relation, ordinary comparison is
A+C = sigma(B+D); swapping the second orientation gives
A+sigma C = sigma B+D. Connect a pair of arms across the edge when they
each admit a complete line in the same old direction with supports
U,V whose union is all six marks and whose intersection is nonempty.
Their direction spaces then span the full even subspace in that
direction. To split a given even vector, assign all entries not in V
to U and toggle one shared pivot if needed, leaving the remaining even
vector on V. An explicit one-hot pivot and the splitting identities
are checked by ordinary Lean.

If the two-by-two graph of such connections admits a perfect matching,
choose either the straight or crossed orientation above accordingly.
The two matched directions can be chosen so that d and sigma(e) differ
and thus form an alphabet basis. Indeed tau closure makes the available
directions of an edge either {A}, {B,C}, or all three, and sigma(A)=C.
Consequently, the mismatch between any four chosen anchor loads can
be eliminated: it has total zero and hence is a sum of two even
selections in the chosen two distinct directions. This proves a real
matching physical color for the quartet. On a two-by-two graph, a
perfect matching exists exactly when no vertex has both incident edges
missing. Therefore a genuine noflow quartet must have a vertex with no
such complete-line span neighbor.

More generally, combine the generators of one complete line in each of
the four arms, with actual orientation palette recodings. If their
rank is ten on the two even six-coordinate vectors, any affine anchor
mismatch cancels. This strict sufficient test allows rank to be shared
across multiple different-direction supports even if the two-by-two
criterion does not directly fire. It needs no cut data.

The application also includes a separate valid **multiset spectrum**
screen: fix a complete finite orbit of color vectors (for example a
multiset of colors under mark permutations). Palette sigma maps each
such orbit bijectively to the one with A and C interchanged; label
permutations preserve the multiset. If two lower occupancy counts
across corresponding orbits sum to more than the orbit size, any
relative placement must match a color. This follows from ordinary
Lean's `density_after_role_placement`. It is safe to lower occupancy
counts componentwise, or to apply the test only to some valid orbits.
No infeasibility conclusion follows merely from failing this screen.

The literal Python control independently expands all even-support
splits and samples actual affine translated lines to check rank-full
positive instances. The separate exact C++ catalogue calculation
reproduces literal oriented line-support spectra for the five-support
thin rows and counts available directions in every relative pair.
A zero palette direction mask is a failure of this sufficient gate,
not a physical noflow witness. No SAT solve or full six-mark theorem is
claimed by this packet.

Run `./replay.sh /path/to/verified/profiles.txt` with GNU C++20, Python
3 and Lean 4.27; catalogue input is pinned and supplied separately.
