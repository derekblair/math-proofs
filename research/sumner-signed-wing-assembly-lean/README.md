# Fully assembled signed-wing embedding: Lean draft

This extends the verified #271 geometry, allocator, and rank modules
at 185a82cbd61d8eac47dedeea54f070d4ea9a8f07. It states the theorem on
a finite host, with the sole geometric combinatorial premise that every
h-seat induced host contains the specified heart. The source list keys
must be duplicate-free, cover the heart index type, and have length
at most h. The two arbitrary nonnegative demand functions specify the
numbers of incoming and outgoing pendant leaves.

The exact host threshold is h plus the two signedWidth values.
signed_width_exact identifies each signedWidth with 2(demand total)
plus h−s−1 for s>0, or 0 for s=0. demandTotal sums over positive
supports; omitted summands are zero by definition. This permits empty
wings, repeated credits, and a parent bearing both signs.

The construction chooses a maximum-forward order, carves the prescribed
widths, finds a core copy in the middle, derives actual median credits
and compatible Finsets, and uses the verified rank allocator. It converts
its output to named, disjoint sets for each source anchor and then to one
arc-preserving Function.Embedding from WingVertex to the actual host
subtype. WingVertex has separate constructors for each heart vertex and
each individually indexed pendant leaf. WingArc represents every required
arc, and extra tournament arcs are allowed. Larger hosts are handled by
restriction, not by assuming monotonicity of local witnesses.

This draft does not formalize a particular theorem that supplies the
universal heart premise (such as Havet–Thomassé), or assert that the
specialization to arbitrary finite tree encodings already exists.
The general heart-with-pendants theorem itself is stated in the exposed
WingVertex/WingArc encoding.

## Exact verification

In an installed math-proofs checkout at the head above or a descendant:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentSignedWingRank Mathproofs.Combinatorics.TournamentMedianOrders
    lake env lean /absolute/path/TournamentSignedWingAssembly.lean | tee /tmp/signed-wing-assembly-lean.log

Require exit zero and eight clean built-in axiom audits, with no sorryAx.
This new module is not kernel-checked here; there was no installed
Lean/Lake and no remote edits or installations. The source is a complete
statement/proof draft, not a verified claim.
