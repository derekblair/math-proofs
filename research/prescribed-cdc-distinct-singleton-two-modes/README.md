# Distinct (1,5) singleton ends and a one- or two-mark middle

Take a robust marked trivalent tree with two common edges in a
path, and both endpoint partitions (1,5). Their singleton marks
are distinct. This packet proves the one- or two-mark middle case
when both five-mark arms are rich, or both are thin. Here rich
means an exact normalized profile contains a complete H (all
high words for one low anchor) or V (all low words for one high
anchor); thin means neither. No tree order bound is used. The
mixed rich/thin case requires a separate inverse check.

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

## Two-mark middle

For a two-mark middle, use the literal two-leaf cherry as its
lower color profile: the exact scalar table guarantees both B,C
at one mark, with the other load fixed by the total. Use the
coordinatewise Pareto upper of all three nonperiodic literal
two-mark profiles' cut envelopes. Thus this combination only
changes the noflow test in the permissive direction. These
envelopes are computed from the inputs; fixed cuts and profile
loads are not assumed to be independent physical choices.

For both rich arms and middle touching at least one singleton,
the additional direct Lean exact line gate handles all actual
H/V anchor pairs without cuts. With two shared middle marks it
still handles H/H, and otherwise the fixed arm can be chosen
V-only. There are 30 relative role choices per exact V-only
birth: fix the other singleton and an unordered pair among the
remaining four labels. From 275,640 environments there are 1,588
rich backward demands, 250 reverse states, and 115,749,965
birth checks. Only two color-contained births are found; neither
meets propagated cuts.

For both thin arms, if the two middle marks are the singletons
there are 5 label roles per fixed canonical thin row. If just
one is a singleton, distinguish which singleton it is and
distinguish the shared middle mark; each orientation has 20
choices. If both middle marks are shared there are 30 choices.
The four cases thus test 16,285, 65,140, 65,140 and 97,710
environment records, and no thin partner fits the actual
inverse target and all cuts even at the relaxed middle profile.
Mixed thin/rich two-mark middle is not claimed here.

The proof is an exact C++ finite certificate, with local palette
and inverse inequalities checked in Lean, not an end-to-end Lean
graph proof. Replay: LE=/path/to/lean ./replay.sh [four-cap-table]
[ordinary-five file OR the pinned Vertical-Terminal archive].
All exact input provenance is checked. Without arguments it uses
the published repository's adjacent cap shards and source
regeneration of the ordinary-five table via fast.cpp/export.cpp.
