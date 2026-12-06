# Six marks, common center (3,5,5), exactly one large H arm

Assume each mark occurs in at least two arms. The two five-label
arms miss different singleton marks. Label x as the private mark
of the large H arm, y as that of the other large arm, t as the
one all-three mark; the remaining three common labels are not in
the small arm. The small arm has support {x,y,t}. Fix actual
stems (A,B,C)=(1,2,3) for H arm, other large arm, small arm.

A full small own-support profile solves by merging x,y,t in the
real tree, using the established robust ordinary four-mark
theorem, then restoring their individual balances with the small
complete profile. Pure pair periods in any actual branch similarly
settle by merging the pair and using the bounded five-mark theorem.
Otherwise the known four-mark orbit table supplies every small
profile on its three actual labels: 58 colored profiles without
pure pair periods or fullness, and 72 undominated clipped-cut
rows against those same exact profiles. All label positions are
transported explicitly. Small x,y loads determine its t-load via
stem conservation, so representing a small option as an (x,y)
pair is lossless for colors.

The non-H large arm is thin or a first V-only rich birth, hence in
the already verified ordinary five-mark thin+first-rich table.
Place its two distinguished labels y,t in fixed local positions
and retain every placement up to the six possible permutations
of the other three labels; the H arm is allowed any relative
placement in the subsequent mask test.

For any fixed small option (x-load u, y-load v), use 64-bit
slices of two large profiles at those respective private-color
loads. The 64 possibilities store the loads of the three common
marks other than t. Their agreement leaves the t-load equation
automatic by total conservation: the two large-arm t-loads add
to A+B+u+v=C+u+v, exactly the small t load. Thus for each
non-H arm profile and small option set, exact bitsets describe
M, the set of all normalized points of the H arm which match
none of the small options. Require any actual H profile to be
inside M∩tau(M). If that mask contains no complete H row, it
cannot contain an actual H profile.

The same necessary relative pair-merge screen as in the (2,5,5)
proof applies. When forming the balanced six-mark load set D,
retain four common coordinates and x; y is forced. The small
option adds its x contribution as a coordinate block shift and
its t contribution inside the common coordinates. Compute the
six-palette union of D. Any missing affine coset of any pure
pair-translation plane would contradict the robust FIVE-mark
relative theorem after merging that pair in the real tree.
We use the unconstrained-stem relative theorem, not a pinned
stem version. The D computed with maximal M is a superset of
the actual candidate's D, so rejection is sound.

The paired cut-demand setup is the same as in the (2,5,5) proof
with an extra actual t bit. For each H-half cut use both choices
of y's side; its x bit and common t bit are fixed by that cut,
and the small exact cost is read at (x,y,t). Demand both global
orientations to reach four after summing the three arm costs.
When using another arm's complementary upper frontier or
aggregating requirements among masked targets, the independent
pair treatment can only relax the true feasibility condition.
The empty global partition is not given a four-cut requirement.

Now use the backwards color/cut pullback and support-preserving
lower-color/upper-cut stencil framework proved in BACKWARD-METHOD.md.
The 18675 literal stencils cover all exact ordinary thin twigs
after assigning each twig one same-support stencil contained in it,
with its cuts upper-bounded at that stencil. The actual unknown
H branch cannot have two rich children unless it is full and
already solves; descend the unique rich lineage to a first
birth. Pullbacks weakly decrease cardinality, and equal-size
blocks iterate cut requirements to saturation. A direct root
terminal needs H; an inherited terminal allows either rich
birth type. The rich-birth containment index and all label
maps are exact and exhaustive.

## Executed result and independent controls

The initial stage examined 124189 contexts whose inverse mask
can contain a complete H. Relative filtering rejected 102278;
the remaining 21911 contexts led to 4521 canonical target masks.
The completed reverse closure contains 15564 masks after
103459500 stencil probes. The terminal gate did 6804429513
literal birth/target comparisons, including 7663 exact color
containments and ZERO cut-feasible terminals, both direct and
inherited. Thus this exactly-one-H large-arm subcase is solved.

An independent literal checker confirms 72 fixed contexts:
24 with no H permit, 24 negative and 24 positive relative
projections, all 15 projected pair spaces, all 16 paired
initial cut demands. Other Lean premises are exposed by the
ordinary inverse-fork and cut-demand proof (ReverseCut.lean).
The exhaustive large-state search is C++, not claimed entirely
checked in Lean.

The two-H case is the separate analytic near-full two-H theorem.
This packet does not claim the two-no-H case with a thin arm,
and does not settle general six-mark quotients.
