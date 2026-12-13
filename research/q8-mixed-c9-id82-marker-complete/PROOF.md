# Complete marker 82 in normalized W16/B12 parity 5/7

This closes only normalized marker ID 82 in the mixed O8/O16, E=41,
W16/B12 parity-5/7, focal-c9, all-eight-axes-at-least-nine slice.
It does not close the other marked cases, all of focal c9, unrestricted
Q8, or a Lean theorem.

The earlier [parity-5/7 packet](https://github.com/derekblair/math-proofs/blob/c2d7ca17b5898b35e2c51148c44fdb32244eb444/research/q8-mixed-c9-b12-parity57-and-id82/PARITY57.md)
searched through boundary/root/stem index (0,3,13), retaining its one
overlap-four literal crossing. The later [exact terminal packet](https://github.com/derekblair/math-proofs/blob/725b90e5c47ce4bee7d0c8192b95367792ed5bcf/research/q8-mixed-c9-id82-retained-terminal/PROOF.md)
excludes the unique decoded parity state at that index. Both ordinary
repairs describe every completion of that same parity state, and they
differ by the cut of vertex 1. We leave those inputs and the terminal
unchanged.

## Exhaustive crossing census

Use the same literal normalized marker row and weight-16 shift catalogue.
Marker 82 has seven odd projected directions, so its crossing
multiplicities are one threefold direction and six singletons. Among its
marked W16 lifts, precisely 19 boundaries have odd vertex counts 5 and 7
on the two cube vertex parities. The independent boundary checker
enumerates the size-two and size-four XORs of closed Q7 neighborhoods
directly (with 128-bit masks), and obtains the same 19 exact masks
without using the split catalogue or marker code.

The side with five odd vertices has surplus four, so its exceptional
degrees are (4), (5), (2,2), (3,2), or (3,3); the opposite side has
surplus two, hence one degree in (2,3). Leaf vertices all have degree one.
The previous coface cap requires adjacent crossing pairs plus at most
two parallel pairs to reach eleven; this leaves only (5,3), (5,2),
(4,3), (3,3,3). Pick any exceptional roots of the right parity and
B-membership, choose their actual joining edges, choose disjoint
degree-one neighbors for their remaining incidences, and pair the
unmatched degree-one leaves by ambient Q7 edges. The source enumerates
every raw matching permutation as well as comparing the successful
matchings with the earlier recursive matcher. A separate independent
generator instead chooses every root's complete actual neighbor set
first, requires reciprocity at exceptional root pairs and distinct
degree-one neighbors, then chooses the most constrained leftover leaf to
match. It agrees exactly, including zero-candidate boundaries.

The full work has 97 rooted placements, 732 stems, 1,116 raw
matching permutations, and 120 literal crossing graphs. The strict
suffix after (0,3,13) alone contains 700 stems, 1,066 raw permutations,
and 107 literal crossing graphs. The 12 earlier graphs before the
checkpoint all fail the axis count; the checkpoint is a surviving
crossing. Among all 120, 24 fail the coface-mask size, 72 fail the
axis budget, and 24 survive both of those necessary geometric tests.
The additional conservative filter in the inherited source does not
remove any further candidate for this particular marker. A separate
literal checker recomputes all 672 Q7 squares for each crossing and
matches those exact reject categories, with 60 axis-budget rejects,
24 coface-size rejects and 23 geometric survivors in the strict suffix.

## Affine completeness and exact transported refutation

Every survivor has |D|=24 for the exact coface toggle mask D. In a full
41-even-square state with nine focal crossing squares, the two Q7 facet
masks have total size 32 and symmetric difference D, hence their
overlap is exactly four. Reduce the target and all outside columns
modulo the 24 columns of D. For each of the 24 independent input
crossings, the inside rank is 24, leaving no kernel, and there are
648 outside columns and 209,628 distinct pair XOR keys. Enumerate each
four-subset uniquely as its first and last increasing pairs, with the
first pair's larger index smaller than the second pair's smaller index.
Exactly one complementary pair hit and one legal lifted facet state
occur for each crossing; no cap is used to reject any state. Each lift
is checked in the original affine rows, passes all 1,792 literal full
3-cube cocycle checks, has 41 even squares, proper (8,16) odd diagonal
weights, and every axis has at least nine. A separately implemented
low-pivot decoder builds its own row order and incidence relations,
checks one exact hit for the terminal anchor, and recovers its entire
literal 41-square mask independently.

There is only one cube-permutation orbit of these 24 **actual full
square masks**: the witnesses are exactly all 24 permutations of
coordinate positions 3,4,5,6, fixing the other four positions and with
no translation. The literal transport checker matches both the actual
nine crossing edges and all 41 squares for each map. A separate orbit
control checks all 24 distinct pairings, matches the transported
vertex-syndrome bits, and uses the ordinary cube incidence covariance
for the all-zero 3-cube rows. Conjugating the prior terminal input
back to common original cube coordinates gives exactly the literal
mask at (0,3,13) for each of its fixed repair normalizations. A cube
coordinate permutation preserves all edges, squares, and cardinality,
so a square-free 683-edge completion of any of the 23 suffix states
would transport to a completion of the refuted anchor. No halo model
is reused for an unmatched parity state. This excludes all of marker
82 for the stated slice, not any other normalized marker.

Replay `bash replay.sh` in a clean extraction with Python 3 and
a C++20 compiler. All complete receipts and exact census inputs
are covered by the manifest. The 608-model anchor's clean terminal
replay is the separate pinned prerequisite above; this packet does
not repeat it.
