# Complete five-fixed class in the unsigned local model

In the unsigned order-12 elation-semibiplane reduction, a fixed-point-free
local involution cannot fix exactly five of the eleven matching colors.
This applies to the stipulated local model and its bound that the underlying
one-factorization has no automorphism beyond the chosen involution. It does
not exclude other involution classes or establish whether an order-12 plane
exists. It is not an end-to-end Lean proof.

The [structural census](../pp12-k6-five-fixed-support-skeletons/README.md)
classifies 151 unordered support triples, of which 60 survive capacity and
parity. Two exact invariant-color skeleton computations agree on 1,723
normalized skeletons. The [physical census and literal transport audit](../pp12-k6-five-fixed-physical-normal-form/README.md)
then identifies 172,164 marked orbits: 15,210 have additional stabilizers
and cannot satisfy the local automorphism bound; the remaining 156,954
are checked individually below. The [pure kernel proof](PURE-KERNEL.md)
is a separate check of suppression of gauge and labeling artifacts.

For each free physical representative, a deleted vertex supplies five
edge-disjoint rainbow 2-factors on the other eleven vertices, each using
every matching color exactly once. A pair of roots can fit the unsigned
model only if its five-by-five overlap matrix has entries two except for
exactly one entry one in every row and column. This condition forgets the
names of the root anchors, and is therefore a necessary relaxation. The
same requirement for all six pairs of four chosen roots gives a quartet
test. The rooted condition and the automorphism bound are inherited from
the [seven-fixed reduction](https://github.com/derekblair/math-proofs/blob/3793e1b61c1b7e3249f57e2b9e2efb330e7290a8/research/pp12-k6-seven-fixed-complete-exclusion/README.md)
and [Moorhouse's elation-semibiplane local model](https://ericmoorhouse.org/pub/planes.pdf).

Two exact programs make separate domain enumerations and compatibility
searches:

- The primary program uses the smallest current color domain, incident
  edge masks, and an exact-cover branch on the least supported remaining
  edge. It transports deleted-vertex domains across the given involution.
  It finds 86 empty-domain cases, 156,476 exact zero-pair cases, and 392
  quartet fallback cases.
- The alternate program keeps a fixed color order, prunes only if the
  remaining edges cannot supply a required vertex degree, branches on a
  fixed uncovered edge, and explicitly regenerates each partner domain.
  It finds 94 empty-domain cases, 156,468 exact zero-pair cases, and 392
  quartet fallback cases.

Both independently checked all 156,954 representatives, and in their
common fallback cases obtained the same 2,773 links, 17 paths, zero
triangles and zero quartets. A bound on when to try a quick pair test
changes search order only; every remaining case runs exact fallback.
The C++ searches contain no silent cutoff on possible domain sizes.
The separate Python audit checks coverage, equality of common domain
counts, orbit labels and every rejection/fallback record.

Run `bash replay.sh` with Python 3, GNU/Linux coreutils and a C++17
compiler. It regenerates and checks the physical roster, runs both exact
searches in bounded parallel shards, and verifies the full log digests plus
the per-cohort audit. For an already generated roster use
`bash replay.sh --ready-roster /absolute/path/to/roster.txt`; its checksum
must match. Set `JOBS` to control the number of simultaneous shards.
