# (5,5,5), all three arms thin: complete exact terminal scan

Use the verified rooted five-mark thin catalogue for each of the three arms. This is valid on a robust noflow six-mark object: a full arm or a pure pair period would give a flow after merging the pair and using the relative five-mark theorem, and no rich descendant can have a thin ancestor. The cut envelopes provide valid upper bounds separately on complementary mask pairs; surviving these checks does not establish realizability.

Name the noncommon labels x,y,z, and the common labels t1,t2,t3. A is missing x, B is missing y, C is missing z. The three arms may be permuted, and the names x,y,z permuted with them, because the physical stems can be renormalized by a global palette change. Make C the largest color profile; among the remaining arms make A the larger (using any representative order for ties). Fix A up to the residual group S3 on t1,t2,t3 and exhaust all orientations of B relative to this A. Every allowed actual A and B is reached, including exact cut envelopes at each orientation. Cut caps are invariant under profile stabilizers, independently checked on all 51,807 records.

For each A/B pair and each (a,b) in F2^2 × F2^2, respectively the loads at x and y, form the union over the four possible z-loads c of the XOR sumset of the compatible A and B slices at t1,t2. The pairs of common loads outside that union are exactly C's possible colors in a noflow object. Agreement on t3 is automatic whenever the private coordinates and t1,t2 agree, since each side's load sum equals its stem. CenterMatch.lean verifies this sufficiency. Normalize the result to stem C and intersect with its transposed-palette tau image; a real C is tau-closed, so it must be contained in this mask. SupportedNonstem.lean supplies a necessary projection check: every supported mark of a multi-label arm attains both nonstem physical colors in its rooted profile.

In THIN-FORWARD, a binary trie over all labelled full-support thin profiles is queried for a C contained in this mask with cardinality at least |A| satisfying all paired cut tests. Each trie node bounds color size from above and records the intersection of its descendant profiles; either test can only discard impossible descendants. The exact leaf cut test loops over all nontrivial global cuts up to complement. A preliminary cheap test on the two A/B costs for the shared noncommon z uses the third arm's cost bound (0,1). This preliminary cut rejection is necessary, not additional. The equivalent THIN-FAST compiles all needed 16-bit XOR sums into a lookup table and permits explicit contiguous outer shards.

A separate exploratory SAT/CEGAR route was not needed. It uses ternary no-match constraints, conservative robust cut flags, and valid exact catalogue nonmembership clauses. The result below is instead from the complete direct search.

THIN-FASTER uses the same exact convolution as THIN-FAST, but verifies
the involution intersection slice by slice. In the physical alphabet the
palette involution fixing stem 3 exchanges colors 1 and 2. A private-load
pair and its image can be handled together; their two permitted common-load
slices are intersections exchanged by the same involution. The number of
still possible points is a safe upper bound throughout this pass. A
six-mark obstruction requires an arm C of cardinality at least the chosen
median arm, so a shortfall can return immediately. As soon as all slices
with private x-load 1 (and later y-load 1) have been computed, reject if
those slices contain no point: a supported label in C requires both
nonstem colors. An exact 200,000-fixture replay compared this routine to
the older full-word convolution on literal profile pairs. The conditions
are conservative for precise leaf lookup; no approximate hashing is used.

The optional THIN-CUT-GATE implementation adds the all-subset scalar/cut
lemma (SingletonCutFlux.lean). Its independent validation of the stored
cut convention is included. It is not required for THIN-FASTER.

## Complete census

Three exhaustive ranges of a shared outer ordering ran on one toolchain:
[0,15500) with the reference exact no-match pass, [15500,50000) with the
tau-slice pass, and [50000,53654) with exact table convolution. The proof
of ordering agreement is the literal shared input and S3 order code;
`audit_shards.py` checks this against all three source versions and
totals the source logs without counting the boundary row twice. The
disjoint ranges respectively evaluated 634,758,048, 6,222,531,970,
and 1,054,817,249 first-profile/relative-second-profile pairs. None
admitted an exact third profile passing the conservative paired cuts.
The three output files of candidate triples were empty.

Together with the companion cases of one or several rich arms, this
excludes the entire common-center (5,5,5) support shape. The union with
the other completed no-full-arm shapes excludes a singleton common
Steiner intersection I in a robust six-mark noflow tree. It does not
exclude a nontrivial I or the general six-mark case. The terminal scan
here is exact C++; the symbolic equivalence and scalar lemmas are
verified separately in ordinary Lean, not an end-to-end Lean proof.

`SCOPE.md` assembles the common-edge reduction and all dependency
cases. The replay computes and matches the entire ordered sequence of
literal S3 orbits, including each member's color profile and paired cut
data, through all three executable paths before it runs the mixed shards.

With a verified profile catalogue already available, run
`MODE=checks bash replay.sh profiles.txt` for the exact input,
ordering, differential-search and scalar controls, plus the four
local Lean files. This does not rerun the expensive terminal shards.
The default replay runs and checks all three shards.
`HellySupportCounts.lean` checks the common-center support argument
and the seven integer patterns in ordinary Lean.
