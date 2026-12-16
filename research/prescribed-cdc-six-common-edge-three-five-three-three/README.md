# A single common edge: disjoint (3,3) versus overlapping (3,5)

For the established six-mark robust-tree reduction, suppose the four
exterior arms on a common edge consist of a disjoint (3,3) partition
at one end and sizes (3,5), overlapping in two marks, at the other.
This packet rules out that noflow geometry, for both thin and arbitrary
rich five-supported exteriors. Every exterior support is proper and
each endpoint union contains all six labels, so the common Steiner
intersection is exactly this edge. Other endpoint pairs and longer
common cores are not inferred.

Normalize the overlapping end to supports 7 and 62, i.e. {0,1,2}
and {1,2,3,4,5}. At the partition end choose its triple containing 0.
Its intersection with {1,2} has size 0,1,2, giving respectively masks
25, 11, 7 under the S2×S3 stabilizer. Ordinary Lean exhausts all ten
triples containing mark 0 and checks all three distinct orbits.

## Monotone inverse and exact cut demand

Every true obstruction lacks a pure-pair period in each exterior
arm: the established robust five-mark merge-and-restore theorem
would otherwise solve it. The three small arms therefore have the
58 literal non-pure-K rooted three-support profiles/cap envelopes
from the verified four-mark input. For a fixed triple of these
profiles, compile both stem-B/stem-C orientations of the (3,3)
endpoint exactly. For each old five-supported load q, the unknown
arm in the fixed ordinary orientation may choose q exactly when some
known three-arm load pairs with it at the other endpoint. Complement
these matchable loads, then intersect with the old tau image since
any possible unknown profile is tau closed. A noflow unknown profile
must be contained in this derived inverse mask.

For a physical cut index u=2m+x normalize x as the placement of
mark 0, absent from the unknown arm. The three-arm sees u&7.
For each choice of old five-arm paired costs (a,b), independently
test both x choices using the actual three-arm and opposite-end cap
records and the exact clipped min cut product. Store the surviving
upper inverse demand pairs (4-a,4-b). If an actual old five-arm cost
record can realize a robust whole tree, then all these necessary cut
tests admit it, even when different exact cut subsets use independent
upper records. The previously proved two-terminal scalar projection
prunes masks whose possible flux and needed cuts are incompatible.

A coarse monotone option reduces the 58 small masks to six literal
color minima (three size 4 and three size 12) with raised upper cut
envelopes; it is useful as a first screen but alone does not close the
problem. The final exact root pass uses all 58 conservative literal
records, 195,112 triples per geometry, 89,262 after the omitted-mark
singleton gate. No conclusion is based on the coarse front end.

## Thin and rich closure

A putative thin five-arm contains one of 17,595 placed color-minimal
profiles, with an upper cut envelope covering the owner's original
record. Subset tests give 840, 867 and 12,279 coarse cut-possible
triple rows. After uniting compatible cut demands per inverse mask
(or raising those demands conservatively when needed), this is only
101, 73 and 12 distinct target masks. Restore every one of 298,615
literal five-support thin profiles with its exact catalogue upper
cut envelope; if relabellings duplicate a color shape, unite their
upper cap records rather than dropping a cap. The three stages
find 657, 627 and 3,423 full color containments, but zero can satisfy
even the aggregated necessary cut demands.

A putative rich five-arm requires a full H or V line in its inverse
mask. There are 947 literal root masks, whose conservative demands
take 452 canonical root states. The established arbitrary-depth
one-rich-child reverse rule applies: two rich children would give
a trivial positive profile, while a sole possible rich child must
fit the exact inverse of an admissible cut-capped thin sibling.
The reverse closure visits 785 states, then performs 661,527,322
literal direct/inherited rich-birth comparisons; 1,334 color matches
produce zero cut-compatible cases. This is an arbitrary-depth
reduction, not a bounded family of literal rooted trees.

Independent Python controls reconstruct all six-coordinate colors,
all 31 cuts, exact inverse masks and cut demands on 588 literal
triples, 196 in each geometry. The raw fixture output is regenerated
and hash-checked. Ordinary Lean verifies the mask orbits and the
previous reverse-cut algebra. The finite terminal checks are C++;
this is not an end-to-end kernel graph theorem.

Use `./replay.sh ROOTED_FIVE_CATALOGUE ROOTED_FOUR_CATALOGUE [HASHED_CACHE]`
with C++20 and Lean 4.27. Input catalogues are the two separately
verified roots indicated by the pinned hashes. Without the cache, the
source regenerates both the thin minimum list and cap owner envelopes;
with a cache, both are checked for the same exact digests.
