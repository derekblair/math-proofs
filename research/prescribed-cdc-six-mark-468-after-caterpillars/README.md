# After the two-cherry theorem: at most 468 vertices conditionally

A monochromatic-cherry-free robust six-mark noflow tree has at
least two and at most ten distinct mixed cherries by the earlier
proved reductions. The independent all-caterpillars theorem in
this stack excludes the two-cherry count: an internal tree with
degree at most three and precisely two leaves is a path (if a
degree-three vertex exists, there are at least three leaves).
Thus any obstruction can be reduced to one of the m=3,...,10
rows. Neither the complete six-mark assertion nor exhaustive
search of this remaining finite family follows.

The earlier canonical four-cut partition caps for m=3,...,10
are 60,55,50,40,31,25,20,19 chosen pendant positions. The previous
overlapping transfer-state automata already established the
maximum irreducible shaft-length table A(p) for each protected
count p=0,...,70. The table here is byte-identical to that
packet's STATE.log (SHA256 fb5ff62602a9b79cccf70511dca22184bc4ba353ced4548c8ca4d8b630367e37).
Replay the previous packet to regenerate the table by two
independent exact state constructions. This packet simply
checks two linear envelopes on that exact table. For p≤50 we
use 4A(p)≤36+13p; for p≤70 we use the previous
25A(p)≤225+82p. Sum the applicable envelope across 2m−3 shafts
and add 2m−2 junctions. The resulting total physical caps for
m=3,...,10 are 456,464,468,444,424,426,434,466.
The maximum is **468**, matching the previous external exact
max convolution after dropping the m=2 row. Lean checks both
envelopes and the final numeric maximum; the underpinning
physical reductions and computational proofs remain separate.

Run `LEAN=/path/to/lean bash replay.sh`.
