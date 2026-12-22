# Certified disjoint J/J shard: fixed lower A profile 0

The full six-mark problem and the rest of the disjoint-omission
geometry remain open in this work. This packet excludes precisely a
single normalized finite shard: at the ends of a common edge, the
thin five-support arms omit respectively 0,1 and 2,3. The first
arm (omitting mark 0) has selected lower profile index 0, which is
the lexicographically first of the 17,595 literal conservative
minimum profiles in the pinned normalized catalogue. Its four
64-bit words are:

    0 0 80408080 842188220cc00000

The profile has 16 attainable colors and is itself a five-leaf
stencil. This is compatible with its two opposite-arm pair relations
both being nondominated. The statement concerns the
selected lower row and its valid upper cut envelopes, not every
larger profile which happens to contain this one. The extremal
configuration is normalized so that arm A has no available
same-direction affine-span neighbor. This is without loss of
generality for seeking a noflow configuration among the shards:
if every vertex of the two-by-two cross-end affine-support graph
had an incident good edge, the graph would have a perfect matching.
Those two spanning directions can be chosen independent after
palette recoding, giving an actual match. The labels of an
isolated arm may be normalized to role 0.

## Exact input and conservative reduction

The input is the already verified five-mark rooted-profile catalogue,
with SHA-256 `93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3`.
The source-only replay regenerates and checks every intermediate byte
hash. The known mixed five-leaf result is a dependency: a quartet
with a five-leaf-dominated opposite-arm relation in *either* pairing
already has an exact match. Thus all four cross-end pairs in a genuine
obstruction must have nondominated relations. At role 0, both outgoing
relations must additionally not offer a good affine-span edge.

`coverage.cpp` reconstructs all cap-free paired mask subsets
and prints the full nondominated bitmap catalogue.
`owners.cpp` reconnects the exact bitmap to each oriented lower-arm
pair and tests both available old affine line palettes. The B,C
supports coincide under tau, the relative palette involution.
The ownership table is expanded by the S4 action fixing the two
pair omissions, then the supports are relabelled to the actual
quartet positions. `domain.cpp` computes all allowable old row
IDs in the fixed-A shard. A noflow original would have been in
these domains: C,D each need their double-hard edge from A;
B needs at least one nondominated edge to each of their domains.
The three remaining domain sizes are 13,996, 10,608, and 12,428.
These are necessary restrictions only, not a claim every entry
participates in a noflow original.

`caps.cpp` gives each canonical genuine old row a contained
lowest-family row, preferring the largest such bitmap, then lowest
row ID. It carries over all label placements. For every lower
row and every complementary cut pair, take the coordinatewise
upper antichain of all cut caps it inherits. This preserves every
physical possibility, even though different cuts need not choose
compatible source trees. The SAT model incorporates every one
of the 31 canonically representative nontrivial cut masks using
the monotone paired fork-cap recurrence. A formula proof therefore
rules out a deliberately larger universe than the represented
physical quartets.

## Exact SAT semantics and certificate

The CNF generator uses a binary decision tree per role, each leaf
an exact allowed old profile. A chosen node implies all common
present and absent color bits; a unique path to one leaf is
forced. Exact profile availability need not be reconstructed by
the solver's chosen endpoint variables: forward palette-XOR
clauses already make each actual obtainable 1,024-space color
true at its endpoint. The clause for each physical value forbids
its presence at both ends. Thus a model would yield an actual
pair of disjoint color masks, and each such disjoint symbolic
quartet respecting the supplied cut caps would extend to a model.
Exact assignments to intermediate endpoint availability can be
chosen as the actual fork images.

Every profile choice also implies its upper cut cap for each
representative mask, and each selected pair implies the exact
upper antichain cap of its endpoint. Disallow incompatible paired
caps between endpoints. The affine isolation clauses require
the two edges from A to have no common old-direction spanning
support. There are 75,642 additional safe positive rank tests
encoded as negative clauses: if four selected complete line
directions, under ordinary or swapped palette recoding, span
all ten independent even-load bits, the four affine anchors
can always be made equal. Thus their four line availability
flags cannot all hold in a noflow quartet. These are logical
consequences of actual matching, not heuristic solver assumptions.

The exact generated instance has 80,504 variables and 4,724,915
clauses; SHA-256 `aede60e4ff3154ef02db0deb4170992fd3d457259c8f90947557a8a8c153cf0f`.
On this instance CaDiCaL produced a binary LRAT proof, retained
separately in the workspace (no upload needed). Its raw SHA-256
is `9e9fc4c661ba9c30decd519405596fb58ff9a0134bbb25c02cb6a77596d6537d`
and the gzip container SHA-256 is
`e8fa17884ee7061522c84849193adf921936bf51ec8e66463c43683bd1774462`.

The independent C++ checker parses the exact original CNF and
binary proof, verifies that all hints are strictly earlier pure
RUP hints, finds the backward dependency cone of the empty
clause, and checks every used ordered unit propagation chain.
The reduced instance has 305,940 input clauses, 20,909 used
learned clauses and 2,283,522 checked unit inferences. Deleting all other input clauses gives a weaker CNF; its UNSAT
certificate therefore applies to the full CNF. The replay then also
checks the reduced certificate with Lean's standard verified
LRAT checker using the ordinary executable entry point
`lean --run CheckShardLRAT.lean`. The checker accepted and
`check_sound` depends only on standard Lean axioms. The executable
replay relies on Lean compilation/runtime for evaluation; it is not a
kernel-elaborated closed equality proving `check = true`. No native
reflection is invoked by the separate small algebra proofs. The ordinary
Lean files independently check the algebra, paired cap monotonicity
and the complete-line support basis argument. This is not a single
kernel-evaluated theorem of the graph reduction or of full six marks.

## Reproduction

Run `./replay.sh /path/to/verified/profiles.txt /path/to/proof.lrat.gz`.
With no proof argument, the same script runs CaDiCaL locally, then
checks its independently generated certificate. A known-proof replay
checks the exact original, raw and trimmed certificate hashes. A new
valid proof can have different proof-cone hashes but must apply to
the exact same reconstructed CNF. The source packet has no binary
or credentials, and makes large temporary outputs in a local directory
which is removed on exit.

This proves the fixed-A=0 shard only. No claim is made about other A
rows, about the whole disjoint J/J case, or about the six-mark
conjecture.
