# Six-mark proper splits with at most two shared labels

A finite trivalent tree has six nonempty marked leaf groups.
The rooted quotient identifies equal-label leaves. Assume at least
four edges in every cut separating two mark vertices. A tree edge
defines two rooted halves with a virtual parent at the midpoint.
A label is shared if it occurs on both halves, and exclusive to a
half if it occurs only there. We restrict to proper splits: each half
has at least one exclusive mark.

A split cannot share zero labels, since the split edge would cut off
whole mark groups. If it shares one label t, append a virtual stem
leaf of label t to each half. Each new marked tree is robust: for
any cut separating its labels, put the entire other half on the
side of t. This extends the minimum clipped cut without increasing
its size, independently of the virtual parent side. Each capped
tree has at most five labels and therefore has a nowhere-zero
four-flow by the already established smaller-mark results. Match
stem colors by a global palette permutation, delete the virtual
leaves, and glue. The two identical inferred fluxes at t cancel;
all other labels are already balanced inside their half.

Suppose the shared labels are u and v. The smaller side has
exactly three or four active labels (with one or two exclusive
labels), and the other has at most five. Fix the stem's color A=1
for either rooted profile. All exclusive labels in the smaller
half must be balanced; the remaining interface is the attainable
set S of XOR values at v. The XOR at u is then A plus the value at v.

For each assignment of sides to its exclusive labels, let c(M) be
the rooted cut value clipped at four, with the virtual parent on
side zero. Every nonempty exclusive-only mask must have c(M)≥4
by whole-graph robustness: put the entire opposite half on side
zero. Let p,q be the minimum c(M) among all exclusive assignments
with (u,v) assigned (1,0), (0,1), respectively. Complemented masks
account for the other possible virtual parent side.

The exact four-mark rooted state certificate (2,871 representatives)
covers both three-label halves, by using one dummy absent label,
and four-label halves. Label presence is detected by c({j})>0:
a marked leaf on side one forces a crossing from the side-zero
stem; if the label is absent, no crossing is needed. Project every
state and permutation with the stated exclusive-only cut condition.
If the complete four-mark color profile is full (omitted from the
certificate by its known absorbing rule), S is automatically full.
Among all other cases, the exhaustive projection yields only these
three possible nonfull interfaces:

    S={2,3},     (p,q)=(1,1)
    S={0,2,3},   (p,q)=(1,2)
    S={1,2,3},   (p,q)=(2,1).

They are realized exactly by simple two-label caps: an (u,v)
cherry H, the root with children H and a v-leaf, or the root
with children H and a u-leaf, respectively. caps.py directly
enumerates the local choices and cuts independently.

If S is full, the opposite half can be balanced at its exclusive
labels with some v-flux: merge u,v and append a stem leaf bearing
that merged label. This capped tree is robust because a cut after
the merge can put the entire smaller half on the shared label's
side. Solve its ordinary at-most-four-mark flow and lift it to the
unmerged profile. Choose its palette so the stem is A. Match that
load using S, and glue the halves.

Otherwise replace the smaller rooted half with its matching cap.
When u,v are on opposite sides, the minimal cut cost of the cap
equals the minimum over all assignments of the removed exclusive
marks to one of the two sides. Therefore the resulting global cut
has the same or greater clipped cost: any assignment violating
robustness would extend to such an original cut. If u,v are on the
same side, put all removed exclusive labels and the entire
smaller half on that side. Its rooted crossing contribution is
exactly 0 or 1 according to the virtual parent side (if the marks
are on the opposite side of the parent, one stem edge suffices
and some crossing is necessary). The same holds for the cap, so
robustness again holds. The outer graph has at most five marks;
solve its ordinary flow. Rotate its palette to the fixed stem A,
reinsert the smaller actual rooted half realizing the same v-flux,
and glue. This proves the split has a flow.

Consequently in a possible six-mark obstruction, any proper
split must share at least three labels. Equivalently its edge lies
in at least three of the minimal subtrees spanning a label's
leaves. In particular, a rooted branch whose support has at most
three labels cannot contain all occurrences of even one of those
labels: the outside then has an exclusive mark as well, and the
overlap count would be at most two. This is a necessary structure
of a counterexample, not a solution of the whole six-mark case.

## Separate overlap-three diagnostic

For overlap three with both halves proper, the support sizes are
four and five. Three_shared.py enumerates 288 feasible nonfull
projected four-mark interfaces, now testing 8 shared cut masks
and the full joint boundary flow set of the three labels, after
balancing the exclusive fourth mark. A comparison against all
217 labeled nonfull actual three-mark cap states shows that 268
of the 288 interfaces have a cut-dominating cap whose boundary
profile is contained in the actual interface. Such a cap reduces
that split to the five-mark theorem exactly as above. Twenty
exceptions remain; additional tests (forcing palette-hull
coverage using a robust five-mark cap, or forcing all pinned
loads after an extra mark merge to four) do not remove them.
No universal overlap-three claim is made.

## Replay and scope

Run these from this directory with Python 3:

    python small_side.py four_mark_16digits.txt
    python caps.py
    python three_shared.py four_mark_16digits.txt

The literal 2,871-input rooted-state certificate is from the
published/audited robust four-mark work; the new calculation is
a projection and gluing theorem. The full graph transfer is written
mathematics plus an exact finite check, not end-to-end Lean.

The at-most-two proof also applies to the first failing mark count
k≤7, since among the k−2 exclusive labels the smaller side has at
most two. For any larger k its same conclusion holds on edges
whose smaller side has at most four active labels, conditional on
the required smaller-mark existence results. This does not assert
the full seven-mark result or a result without robustness.

Repository replay: `bash research/prescribed-cdc-six-proper-overlap/replay.sh`.
The four-mark table already lives in `../prescribed-cdc-four-circuit`
as four ordinal shards; the script assembles and checks the exact
input rather than duplicating it.
