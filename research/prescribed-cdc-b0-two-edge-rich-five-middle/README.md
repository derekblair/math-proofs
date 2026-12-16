# Two-edge path, disjoint 3+3 endpoints, rich five-mark middle twig

Fix a physical six-mark robust trivalent tree with exactly two common
edges, forming a path. At both endpoints require the literal exterior
branches to have disjoint supports (3,3). The middle exterior twig
has five supported marks and its exact stem-normalized profile
contains a complete H line (fixed low word) or V line (fixed high
word). Then there is a nowhere-zero Klein-four flow. No bound on
tree size or multiplicities is used. Thin middles are outside this
packet. It relies on the ordinary robust-five flow and its certified
thin and first-rich-birth catalogue.

Use exact four-label data restricted to full local support three for
each of the four endpoint exterior branches. Per-profile cut cap4
data are separated into each of the true paired mask antichains.
A pure pair translation period can be excluded only in an ORIGINAL
physical branch, by merging its marks, using the ordinary robust-five
flow, and restoring via the period. This is the same as in the
middle-four proof. Each normalized local three-mark arm has a
contained lower stencil with coordinatewise upper cut frontiers.
All actual branches remain represented. Propagate cuts and profiles
through the actual two-edge shape as in the middle-four packet.
A 5-mark middle H/V line represents a lower set; take its tau image
too, and use (4,4) as a deliberately permissive paired cap on each
nonconstant local cut. When the local cut mask is constant, its cut
pair is known exactly.

Three relative role patterns suffice. Across the 32 possible line
anchors and thin-arm cohort stencils the coarse search takes 124,416
pairs, with just 14 surviving stencil tuples. Refine the four actual
endpoint colors and cut bounds; 4,670 cut-feasible refinement nodes can
be checked. For every resulting candidate, build the exact inverse
middle mask T: a word is present only if it yields no contact when joined
as a middle load with the given physical left and right endpoints.
Test both it and its tau conjugate, since any real normalized profile
is tau-invariant. This mask must contain the entire real middle profile
of any noflow tree in the refined class.

Check the exact scalar constraints as follows. For any nonconstant
5-local mask all actual scalar sets contain both non-stem colours B,C.
If the allowed target fails this, it cannot contain any full-support
physical middle profile. If the target scalar set has only B,C, then
the paired cap is <=(1,1). If in addition 0 but not A is allowed, the cap
is <=(2,1); if A but not 0, <=(1,2). If both occur the permissive cap
(4,4) is sufficient. This is the established exact scalar cut-recovery
table, used monotonically: actual scalar sets are only subsets of
those in the target. Re-test all 31 marker masks using those caps.

Only four distinct targets remain, with respective widths
88,88,88,70, and none of them contains an H line. A real rich twig
fitting one of them must therefore be V-only. A parent with any rich
child has a complete H: after local palette reassignment either H or V
child provides an H line in one of the two child-colour orders, even
translating by just one attainable sibling load. Lean separately
verifies these finite palette line identities. Hence a V-only twig
must be a first rich birth of two thin children. The prior exhaustive
51,807-record ordinary-five catalogue includes all its nonperiodic
first births. Of these, 9,188 are V-only. Expand all 120 permutations:
no literal V-only birth profile is a subset of any of the four exact
inverse targets. Thus no candidate survives, independently of the
remaining exact cut correlations. This is external finite C++ and
separate Lean identities, not an end-to-end Lean proof.

Replay: LE=/path/to/lean ./replay.sh (optionally pass the exact
four-mark cap table, otherwise use adjacent repository shards).
The finite V-only check uses a 68,215-byte compressed projection
of the predecessor's catalogue, split into nine small textual
base85 fragments. It checks no containment by independently
permuting each target rather than the catalogue. The cut fields
can be omitted entirely since there is zero containment before
any final cap test. Run ./provenance.sh to regenerate from the
adjacent prescribed-cdc-robust-five/fast.cpp and
prescribed-cdc-robust-five-terminal-lean/export.cpp. It checks
both source SHA-256s, the exact regenerated states and profiles,
and equality of every projected byte. For fast independent
derivation, pass the SHA-pinned prior Overlap-Four-Vertical-Terminal
archive to ./provenance.sh. See FINGERPRINTS.txt.
