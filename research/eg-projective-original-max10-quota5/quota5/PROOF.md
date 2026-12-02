# Original projective max-ten: an uncontracted decagon needs at least six larger neighbors

In the natural projective max-ten setting of the decagon guard
archive `bc3741d40f1048f1fa72d1adf19be8327d1d1c2c2abd777d372c6b07915b1136`,
assume avoidance of 4,8,16,32. The bounded d+m palette leaves unmarked
decagons X0 and all other labels P0/P1,H0/H4,B0/B3,O1/O2,N0/N1.
Each X0 had q≥5 neighboring faces of size at least seven by
`75298bb67209582c92edd029788a02967915826ef487bf5a13846d3c85bf4948`.
Here q=5 is also excluded. Thus the original max-ten theorem
holds if each decagon not bordering an original facial triangle
has at most five larger neighbors after shortening. Using original
instead of shortened neighboring sizes gives a sufficient stronger
hypothesis. There is no conclusion for arbitrary q≥6 X0.
The proof is analytic with exact finite checks, not Lean.

## Finite previous necessities

A ten-link around X0 has no H4 by the guard proof. Its only
smaller labels are P0/P1/H0; all others are larger. Its P0
is unique if present: two independent P0 with X0 would give
an unmarked disk perimeter16. The only possible consecutive
smaller pair uses P0 and H0, by the exact simple three-face
boundary with the X0 center. In particular without P0 every
smaller slot is singleton.

Enumerate all three-seat X0 windows by the previous precise
three-face actual seed and one far-corner append. This regenerates
the 468 necessary typed windows from 215,138 exact masks. At
every append the next slot is distinct by simple duality and its
two edge contacts at the known aperture are forced. Each extra
old-face edge contact is optional and of size exactly one shared
edge in a true graph. Cubicity rules out unaccounted shared
vertices. Enumerate all edge choices, orders/orientations,
positive gaps and genuine zero gaps, and compatible marks.
Reject a new slot if its intended distinct corner already has
a third old face. Reject when a selected actual simple cycle
has a mark-lift interval containing 4,8,16,32.

## Without P0

With q=5 there are five smaller singleton seats and five
larger seats, so they alternate. Enumerate the cyclic typed
words with every three-window in the previous list, including
the seam, and quotient by rotations/reversal preserving a
smaller start. There are 3,623. Run a shared prefix trie,
beginning from the actual center/first-two face triangle and
appending each subsequent typed slot with all permissible
optional contacts and marks. Even if a full ten-link were
reached, requiring just final-to-first adjacency is a
necessary but intentionally relaxed closure test. No branch
survives depth seven, where 100,328 exact masks are tested.

## With P0

Fix the unique P0 in the center of a five-neighbor window.
Begin with a P0 seat and its two adjacent rim flanks, sorted
by reversal. From their actual two-facet diamond, extend one
more actual slot on either side. Every compatible mark and
optional old contact is tested. Previously necessary three
windows and unique P0 are the only extra filters. The final
two-sided search has 2,412,312 tested masks and 293 surviving,
distributed over 82 typed five-windows; include their reversals.
Any entire typed ring must contain one of these at its P0.

Extend this typed five-window to a full cyclic word with
exactly five larger seats, require the familiar necessary
cyclic three-window conditions, and use reversal about P0
to select one representative (write positions −2,−1,0,1,2
first, then 3,4,5,6,7; reversal reverses both five-blocks).
There are 15,456 words. Run the same geometric prefix trie
from their first two positions, where all optional contacts
and marks are again generated independently rather than read
from the small-window check. No branch reaches the end, and
every one of the 70,992 compatible masks at depth seven has
a target.

Thus q=5 is impossible in either case and the lower bound
is six. The exact native speed predicate is the same
simple-cycle DFS as in the quota-four packet, and its
same 4,500 independent Python-control masks are checked
in replay. This does not claim anything about global
realizability of the surviving five-window masks.
