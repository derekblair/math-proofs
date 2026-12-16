# Complete disjoint J/J subclass: selected isolated A has size 16

This exhausts isolated lower-A profiles of size 16 in the disjoint
omission case, with no cut assumptions. It is not a theorem about all
other endpoint types or the full six-mark graph problem. The
qualifying size is that of the selected conservative lower profile,
not necessarily any original full rooted arm.

The four thin five-mark arms omit physical marks 0, 1, 2, 3.
A would-be failure has four nondominated opposite pairs after the
separate mixed five-leaf calculation. The affine-good-edge matching
principle allows us to move an isolated role into A; both A--C and
A--D must be both nondominated and affine-bad. The pair ownership
file is derived from exactly these computed tests. As in the
size-31 and size-at-least-48 packets, exchanging physical marks
2 and 3 (and simultaneously the roles C,D) or independently marks
4 and 5 preserves the diagram. The separate inventory computes
35 normalized size-16 rows with nonempty hard domains, verifies
exactly 4,572,213,411 A/C/D triples, and matches both the canonical
row list and the disjoint list of replay batches.

For fixed A, enumerate the hard C and D domains. The admissible
B domain is allowed to be a conservative superset: B only needs
one admissible C neighbor somewhere and one admissible D neighbor
somewhere, not necessarily the current C and D. Thus it contains
every actual possible B after the four-pair preprocessing. No cut
information is involved, including for A=0 (also previously audited
by an independent SAT proof with cuts).

The terminal proof uses two exact mechanisms:

1. When C and D contain suitable affine full lines, a rank-six
   subspace in the right endpoint's ten-bit physical load space
   yields a four-bit quotient. Actual anchored cosets include every
   element of that subspace. Compare the projected loads of A
   and all 256 possible B loads with exact sums of right coset
   anchors. When this fully covers B, an actual flow matches every
   B load. `AnchoredQuotient.lean` verifies the lifting implication.
2. For all remaining right pairs, compute the complete right profile
   Q = (C xor sigma D) union (sigma C xor D) in the inverse-L chart.
   The other endpoint is A xor sigma B. For each a in A, slice Q at
   the mark 1 missing from B and equal to a[1], remove that coordinate,
   then XOR the other loads by a. This returns every matchable B
   load, exactly. A complement smaller than 16 cannot contain B.
   Otherwise invert the palette, take the tau closure and inspect
   its complement for the necessary B support flags or exact candidate
   B-profile containment. All lower profiles used are checked for
   cardinality, tau invariance and adequate support before relying
   on these gates.

The grouped computation of Q is shared across all A values in each
batch, with its full raw computation performed only on pairs still
needing an inverse. For every A, independently check all 256 B
codes on the first 128 inverse pairs, and also check every first 128 deep inverse
per row plus a deterministic stride thereafter, using the direct physical
1024-bit endpoint implementation as an oracle. Deep here means at most
240 matchable B codes. These are additional
controls, not the exhaustive proof rule, which is the exact full inverse
and sound rank-six certificate. All 35 rows give zero unresolved cases.

Across all 35 rows the rank-six anchor proves 1,904,785,135
triples directly. The 2,667,428,276 remaining inverses consist of
2,622,378,504 with all B loads available, 113,260 with more than
240 and 44,936,512 checked with the exact tau, support and B-set
gates above. No deep-branch case is skipped. Sharing across rows
uses a total of 969,334,509 actual Q constructions. The initial
direct-oracle round has 1,146,880 literal B-code comparisons;
the additional 471,808 stratified deep comparisons bring the replayed total to 1,618,688. The archived cold log normalizes only the wording of that stderr label to reflect stratified, not every-deepest, direct coverage.

The optional independent Python normalized row check yields
874,189,455,956 graph-projected quartets in this normalization
and 1,475,918,620,900 with only the common-label swap. These numbers
describe the preceding graph search space, not enumerated physical
realizations. The result is proved via anchored coverage and precisely
4,572,213,411 physical A,C,D inversions or anchor decisions, without
iterating all choices of B independently for every triple.

Replay: `./replay.sh ROOTED_PROFILE_CATALOGUE [HASHED_CACHE]`,
little-endian C++20 and Lean 4.27 (the frozen anchor word format
is little-endian). The no-cache path independently regenerates
the profile and owner files; the optional cache is hash-checked.
The per-band checker reconstructs exact domains and anchor masks,
verifies their byte hashes and complete terminal transcript, then
deletes the temporary per-band data. Ordinary Lean local algebra and
literal controls are included; the full billions-scale outer result
is a finite C++ computation, not a single Lean-kernel graph theorem.
