# Two-edge path, disjoint small endpoints, rich five-mark middle twig

Fix a physical six-mark robust trivalent tree with exactly two common
edges, forming a path. At both endpoints require the literal exterior
branches to have disjoint supports of type (3,3) or (2,4). The middle exterior twig
has five supported marks and its exact stem-normalized profile
contains a complete H line (fixed low word) or V line (fixed high
word). Then there is a nowhere-zero Klein-four flow. No bound on
tree size or multiplicities is used. Thin middles are outside this
packet. It relies on the ordinary robust-five flow and its certified
thin and first-rich-birth catalogue.

Use exact four-label data restricted to full local support three or other prescribed endpoint support
for each of the four endpoint exterior branches. Per-profile cut cap4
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

For two (3,3) endpoint partitions, three relative role patterns suffice. Across the 32 possible line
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

There are three endpoint partition families, with the following totals.
The inverse target counts are after exact scalar-cut recovery.

| Partitions | Geometries | Lower cases | Stencil survivors | Cut-feasible refinement nodes | Distinct inverse targets |
|---|---:|---:|---:|---:|---:|
| (3,3)/(3,3) | 3 | 124416 | 14 | 4670 | 4 |
| (2,4)/(3,3) | 5 | 3473280 | 2 | 748 | 1 |
| (2,4)/(2,4) | 9 | 11635488 | 689 | 182448 | 21 |

If a target contains no H, a fitting rich profile must be V-only.
A parent with any rich child has an H line in one palette order;
Lean separately verifies these identities. Thus any V-only profile
is a first rich birth. For the remaining six targets, each target
contains exactly one H line at all-ones low anchor, but no V. An
actual rich profile therein would have to carry this only complete
line. The independent predecessor projection shows zero such first
rich births. (The all-ones physical anchor is invariant under mark
permutation.) Therefore a candidate root has a rich child, but
no child with H: such a child would yield V at the parent in the
L palette. The rich child is V-only, hence a first rich birth.

Recoding that child's complete V line by L and adding R(q) from
the other child fills an H line whose low anchor is the V pivot
plus the low coordinate of q. Since only one H anchor is permitted
in the entire target, every available q in the sibling must have
the same low coordinate. Its tau symmetry then forces all high
words to be zero. A nonmonochromatic branch has a non-stem scalar
value on every nonconstant supported mask and therefore some nonzero
high coordinate. Thus this sibling is monochromatic. Its root load
is uniquely A on its label, irrespective of how many leaves it has.
For each of five labels compute the exact inverse allowed profile
L(target + R(A at that label)); this suffices because target is tau
closed. Scan all V-only first births against each such target, using
permutations of the target inversely instead of expanding the birth
roster. No birth fits in any of the six H-only cases. The other 20
distinct masks (including a relabeling between two families) contain
no H and fit no V-only birth directly. This is external exact finite
checking with separate Lean identities, not an end-to-end Lean theorem.

Replay: LE=/path/to/lean ./replay.sh (optionally pass the exact
four-mark cap table, otherwise use adjacent repository shards).
The finite V-only check uses a 5,348-byte compressed projection
of the predecessor's catalogue, encoded as one small textual
base85 fragment. It checks no containment by independently
permuting each target rather than the catalogue. The cut fields
can be omitted entirely since there is zero containment before
any final cap test. All targets have width ≤89, as do their
mono inverse images. Therefore only the 557 V-only births of
width ≤89 are relevant. Provenance additionally checks the
empty H-allones-only first-birth projection. Run ./provenance.sh to regenerate from the
adjacent prescribed-cdc-robust-five/fast.cpp and
prescribed-cdc-robust-five-terminal-lean/export.cpp. It checks
both source SHA-256s, the exact regenerated states and profiles,
and equality of every projected byte. For fast independent
derivation, pass the SHA-pinned prior Overlap-Four-Vertical-Terminal
archive to ./provenance.sh. See FINGERPRINTS.txt.
