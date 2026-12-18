# Distinct (1,5) singleton ends and a monochromatic middle

Take a robust marked trivalent tree with two common edges in a
path, and both endpoint partitions (1,5). Their singleton marks
are distinct. This packet proves the literal mono-middle case
for arbitrary exact profiles of the two five-mark arms. Here rich
means an exact normalized profile contains a complete H (all
high words for one low anchor) or V (all low words for one high
anchor); thin means neither. No tree order bound is used. The
proof tests rich/rich, thin/thin and mixed types separately.

Normalize the stem at one of the raw five-mark endpoint branches
to A and reroot there. The rest of the tree builds from the other
five-mark profile by grafting three literal mono twigs: that
side's singleton, the middle mark, then the first side's
singleton. Use exact two child palette choices at each graft.
A genuine stem match uses the zero-load fiber of the environment
at the first singleton (absent from the raw five branch). Its
complement is the allowed noflow target on the five actual labels.

A color target is tested together with all real paired cut demands.
For each local five-mark subset, use both placements of the absent
singleton (a separate one when the visible subset is empty). For
fixed E paired cut bounds (a,b),(c,d), necessary demands on the
raw five-arm cuts are >= (4-min(a,c),4-min(b,d)); Lean verifies the
identity. Cofactor scalar restrictions tighten upper cuts using the
earlier exact scalar cut recovery. No cut condition is inferred
from an arbitrary lower color subset. We may remove only real
pure pair-period profiles, which would solve by merging that pair
and restoring it using ordinary robust-five.

For both rich arms, the succinct Lean gate covers H/H always, and
when the middle equals a singleton it covers H/V if H lies
on the arm omitting that mark. In every remaining no-flow case
one may choose a V-only fixed five-arm; if the middle equals a
singleton choose the arm missing it. An actual V-only profile
can only be a first rich birth, since any already-rich child
forces an H in one palette orientation. Enumerate the prior
9,188 canonical V-only first births. At a mono middle equal to
a singleton, distinguish only the opposite singleton's place
(5 choices). At a shared mono middle, distinguish both that
singleton and the middle shared mark (5×4 choices); all remaining
marked permutations are simultaneous relabelings. The exhaustive
source yields 3,802 and 1,390 rich targets. Run the established
backward rich lineage procedure with exact profile pullbacks,
necessary propagated paired cut demands and the exact first-birth
catalogue. There are zero viable birth rows across respectively
1,837 and 623 reverse states.

For both thin arms, choose one fixed side and consider all three
roles relative to its omitted singleton and the opposite one.
The old exact canonical five-support thin table has 3,257 rows
with exact load sets and per-mask upper Pareto cap pairs. The
high-level profile-inverse tree gives 16,285, 16,285, and 65,140
target environments; an inclusion-minimal color subset and upper
cap stencil is used only for pruning. Any possible cohort is
tested again on the literal exact member profiles and its own
paired cap envelope. No thin partner survives. This test also
exports every possible rich target for a mixed case.

## Mixed rich/thin

The fixed thin side's exact generation exports all 15,288 literal
rich targets from the three relative positions of the mono middle.
After exact role identification, both broad and narrow targets
carry conservative paired cut demands. In this larger run use
a demand-first worklist, allowing only inverse states with a
possible parent demand on all masks. For any real feasible
ancestral sequence the exact normalized carried profile is
contained in the state mask and its true cut minima satisfy
that demand. This property is maintained by the sound observed
sibling stencil and the paired cut inverse. Scalar projections
of any such actual profile are contained in the state's scalar
sets, so the scalar cap upper test cannot rule it out. Revisit
each state whenever merging a new (possibly weaker) root or
advancing demand improves its Pareto summary. This ascending
iteration closes a finite conservative state space; a priority
on mask width does not affect reachable feasible states. Existing
inexact choices introduced by independent cap envelopes only
add possible terminals, never delete any physical branch.

The complete run closes at 8,144 states, with 2,491 expansion
visits and 46,519,425 probes. The terminal scan checks 4,653,068,541
indexed candidate births. 6,684 fit the color mask, but none
meets all propagated cut demands. Thus the mixed case is closed
also. This check is large, but bounded by an explicit UNKNOWN
budget and wall timeout in replay, never a positive result from
a partial scan.

The proof is an exact C++ finite certificate, with local palette
and inverse inequalities checked in Lean, not an end-to-end Lean
graph proof. Replay: LE=/path/to/lean ./replay.sh [four-cap-table]
[ordinary-five file OR the pinned Vertical-Terminal archive].
All exact input provenance is checked. Without arguments it uses
the published repository's adjacent cap shards and source
regeneration of the ordinary-five table via fast.cpp/export.cpp.
