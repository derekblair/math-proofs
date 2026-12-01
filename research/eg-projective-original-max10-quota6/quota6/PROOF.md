# Natural max-ten: quota six and the wholly unmarked all-large rim

Let the original finite simple cubic graph be connected and have a
polyhedral cellular projective embedding with all facial sizes ≤10.
After facial triangle contraction, write X0 for a remaining decagon
(which is unmarked by d+m≤10), and q for its number of larger core
neighbors (sizes 7–10). Assume no 4,8,16,32-cycle. Under the prior
guard and quota-five proofs, the post-contraction marked-core palette
is P0/P1,H0/H4,B0/B3,O1/O2,N0/N1,X0. X0 does not meet H4, sees at
most one P0 and the only permissible consecutive small pair has
P0 and H0. Previously q≥6. Here q=6 is impossible, and q=10 is
impossible if all ten rim faces are unmarked. Thus the original
max-ten theorem holds if each unshrunk decagon has at most six
larger neighbors (after shortening). This is not unrestricted
natural max-ten, the broad Erdős–Gyárfás conjecture, or Lean.

Dependencies: guard packet
bc3741d40f1048f1fa72d1adf19be8327d1d1c2c2abd777d372c6b07915b1136,
quota-five packet e86a30496b19dafdf3dfdc54f31ca2836b1148f56e0a472b57c2880cf7b9aef8.
The guard bound ≤8 X0 contacts can now be strengthened to ≤7 by
packet 3454457abc061d20915448f1397cedba5f8942785b97eb95207d9531b9235a9e;
the wholly unmarked q10 check uses the latter cutoff.

The first stages replay the same exact 468 ordered three-seat
necessary windows around X0, and the two-sided P0/P1 five-window
program. There are 82 allowable P0-centered five-windows from the
earlier replay. The independent P1-centered extension tests 1,393
base-append masks, 35,166 one-side masks and 880,854 two-side masks,
ending at 201 covering geometries across 88 typed words. This
branch has the same geometry completeness: two actual center
facets, append one distinct selected seat at each known far corner,
all optional old contacts, every positive/real-zero gap and mark.
Include reflections of the resulting lists. The filters are only
necessary; no claim any local survivor realizes a whole graph.

* For q=6 with one P0, canonicalize the cyclic ring about that
  unique face up to reversal. Use the necessary five-window at
  that face, the three-window list at every position, and exactly
  six larger seats. There are 99,789 typed words.
* For q=6 without P0, the four smaller seats H0/P1 are isolated.
  Generate all eligible words with six larger seats, apply every
  cyclic three-window and every P1 five-window, then pick the
  lexicographically least representative *among those starting
  at a smaller face just before a longest larger run*. Reversal
  is included before choosing representatives; every cyclic
  word has such a start. There are 35,477 words.
* The all-large all-unmarked rim has only B0/N0/X0 labels, at
  most seven X0 seats, and obeys the same cyclic three-window
  list. Quotient by full dihedral relabeling, obtaining 1,285 words.

For each class, the trie uses only typed letters to choose which
actual next geometry to check; it does not transfer a surviving
geometry from a different prefix. Begin with the actual triangular
dual facet at X0 and first two rim seats. Sequentially append each
distinct next rim face at the actual far endpoint of the last
center edge. Enumerate its optional unique edge to each selected
old face, order/orient all shared edges, and fill positive and actual
zero gaps with all eligible marks. A common primal vertex implies
a common edge by cubicity; polyhedral faces share at most one edge.
An old occupied third-face position cannot be filled by a distinct
new one. This covers every actual prefix, even with optional chords
to arbitrarily early positions. Checking only last-to-first
adjacency at terminal is a safe overapproximation. The exact
primal-cycle predicate examines potential 4,8,16,32 lifts; its
bitset implementation is independently compared with Python
on 4,500 seeded controls as before.

The last tested depth for q6/P0 is 7 (71,332 compatible masks,
zero survivors), for q6/no-P0 depth 6 (259,676/0), and for wholly
unmarked q10 depth 6 (1,022,618/0). In each case no candidate
even reaches the seam.
