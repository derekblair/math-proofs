# Rank-six translation stabilizers cannot obstruct a robust six-mark flow

Let T be a trivalent tree with its leaves in six nonempty marked
groups. Its quotient identifies equal-mark leaves and retains parallel
edges, and is robust if every cut separating two marks has size at
least four. This is a structural exclusion for a potential six-mark
obstruction, not a proof that all six-mark quotients flow.

At any rooted half fix stem A in the palette F2² with other values B,C.
In normalized coordinates the half's load consists of pairs (p,v)
in E×E, where E is the five-dimensional even mark-vector space.
The actual load is B·p+A·(v+t) for an odd fixed reference t.
The profile F is invariant under tau=(p,v+p). Let H be its group of
translation stabilizers; H is a linear tau-invariant subspace.
It cannot contain a pure mark-pair plane K_ij in a full robust
no-flow quotient: merge those two labels, use the known robust
five-mark flow, normalize the stem, pull back, and translate
one side to remove its discrepancy. Pure K is inherited by forks.

A profile is thin if it contains no complete row or column in E×E.
We prove that a robust six-mark no-flow quotient can have no thin
rooted half whose stabilizer has rank ≥6.

## Linear restrictions and profiles of large rank

Write P for the first projection of a tau-invariant subgroup H, U
for its vertical kernel, and W for its horizontal kernel. Tau gives
P⊆U; H is the graph modulo U of a linear map φ:P→E/U with kernel W.
With σ_B(p,v)=(p+v,v), one has

    H ∩ σ_B H = W×W,

because p and p+v must both lie in P, hence v∈P⊆U, and therefore
both p and p+v belong to W. The converse is immediate. Conjugating
by tau gives the analogous equality for σ_C. A horizontal vector
of weight two in W therefore implies both palette-axis translations
on that mark pair, giving a pure K. Any dimension-three subspace
of E has a weight-two vector: if its seven nonzero words had
weight at least four, their total weight would be ≥28, but each
of six coordinate projections contributes at most four, totaling
≤24. Thus W has dimension at most two.

Any `dim(H)≥8` forces `dim(W)≥3` by the second-coordinate
projection bound. If dim(H)=7, then (dim(P),dim(U)) is (2,5) or
(3,4). The first case puts whole vertical columns in F. In the
second case, F is a union of H-cosets. For each p-class modulo P
only one of the two v-parity classes is allowable, as two would
give a whole vertical column. Tau flips the v-parity class when
p is outside U, so thinness restricts p to the two classes in U/P.
If F used both, it would be a single coset of a dimension-eight
subspace and have that extra stability. Thus the only remaining
rank-seven case would be an affine H-coset of size 128.

That affine-coset case is unreachable. In either oriented fork
sum each recolored child's affine difference span lies in H by
fixing an opposite point, and is invariant under the normalized
child stem's palette swap (σ_B or σ_C). Both spans lie in W×W
by the intersection identity. Hence each oriented sum has size
at most |W|²≤16, and their union at most 32, not 128.
A one-leaf state clearly cannot be such a coset.

We also use the exact affine-span form of an arbitrary rooted
profile: at a fork with child label supports S1,S2 its horizontal
difference span is E_S1+E_S2 and its vertical span is E_(S1∪S2),
where E_S denotes the even vectors supported on S. For completeness,
the claim follows by induction. Each child span has its horizontal
square and possibly one additional direction along its own stem.
Taking the two palette orientations spans both recolorings of
each additional direction. Thus the fork span contains
(E_S1+E_S2)² and any remaining direction is the vertical
difference A·p0 between the two oriented anchor points under tau.
If the child supports intersect the sum of even spaces is all
E_union, leaving no extra direction. If they are disjoint,
p0 has odd parity on each support (the two oriented child stem
colors both have B coefficient one), hence contributes the one
extra vertical direction. This establishes the induction, with a
leaf having singleton support and difference span zero.

For dim(H)=6, a thin no-K F must use all six labels: with ≤5,
the even support dimension is at most four and any two independent
no-weight-two even vectors on ≤5 labels have weight four and sum
to weight two. Thus the vertical projection bound leaves H at
most dimension five. The possible (dim(P),dim(U)) for rank six
are (1,5),(2,4),(3,3); the first has complete columns. In the
(2,4) case the same p/v-parity argument confines all p to U.
If the child supports overlap, the horizontal span is all E,
contradiction. If they are disjoint, it is a hyperplane W_root
with p-affine coset off W_root; confining that coset to U, an
equal-dimensional linear hyperplane, would require W_root=U
and simultaneously p in and out of U. This is impossible.

For (3,3) with DISJOINT child supports the rank six case is also
impossible. The two oriented fork sets form two disjoint fibers,
distinguished by total palette load on the first child's label
support (B or C). H acts by translation on these two fibers, and
a kernel H0 of codimension at most one preserves both. In each
fiber the profile is a Cartesian product over the disjoint
labels. Thus H0 restricted to each child stabilizes both its
B-palette and C-palette profiles. The intersection identity
applied after a palette conjugation bounds these two restricted
ranks by 2 dim(W_child). Neither child can have pure K (it
would lift to the parent). Each child support is ≤5 and if its
support is ≤3 it has W_child=0; at most one child has ≥4
labels, and for ≤5 labels its W_child dimension is ≤1.
Therefore dim(H)≤1+2=3.

Consequently every remaining rank-six type has P=U of dimension
three and overlapping child supports, with full affine difference
span E² in F. Its quotient under H has dimension four, so
F/H has at least five points to affine-span all of it. Write
a=p mod U in F2²; over each a there are four possible H-cosets.
Tau acts on their second coordinates by b↦b+a. Avoiding full
columns allows at most three at a=0 and at most two at each
nonzero a. Consequently F/H has between five and nine points
and no full p-block.

## Exact orbit and projected-cut calculation

orbits.py enumerates all 155 three-dimensional subspaces P of
E, then every map P→E/P (represent images by two bits). It
rejects any kernel containing a weight-two vector and retains
3,675 graph subgroups, falling in 19 full S6 mark-relabeling
orbits. Each is enumerated via literal set action on the 64
points of H.

Fix a representative H. Write E=P⊕D, with D a chosen complement,
and let q(p,v)=(p_D,v_D+φ(p_P)). This identifies E²/H with
16 coordinates. For a rooted tree fix an actual stem color c
and define Q_c to be the projected set of its actual loads
after subtracting c·t. Then the exact fork recurrence is the
union of XOR sumsets of the two child profiles in the two
opposite palettes. The child reference terms sum to c·t and
cancel. The action τ descends to (a,b+a) in the quotient,
so one needs to store only Q_A and Q_B; Q_C=τQ_B. This use
of projected sets does not assume H-invariance of either
rooted shape. If one particular terminal half is actually
H-invariant, projected disjointness at stem A is equivalent
to actual disjointness, because that half contains its
whole H-cosets.

quarter_generic.cpp enumerates all finite projected rooted
profiles with six individually named leaf labels. A state
all-full in all three colors is absorbing; it cannot occur
on a side of a bad split when one opposite profile is
H-invariant. All other reachable pairs of projected sets
are kept. Then in nondecreasing order of
|Q_A|+|Q_B|+|Q_C|, propagate exact Pareto frontiers of each
complementary cut pair, clipping at four. This order is
valid because parent |Q_A| is at least either child's
|Q_B| and parent |Q_B| at least |Q_C|, and so on cyclically.
Same-score cycles are saturated before advancing. This
tracks each complementary cut pair exactly; different
pairs may be realized by different rooted trees and thus
the terminal cut test only over-approximates robustness.

Test every high-rank candidate side using the established
five-to-nine-point, full affine span, and no full block
conditions, against every opposite projected state.
The 19 scans contain ZERO projected-disjoint split
pairs passing the necessary cut test. An optional
extra mark-merge condition is computed but not used,
since there were no cut-possible pairs at all.

Consequently any thin half of a robust six-mark no-flow
quotient has translation stabilizer of dimension at
most five. This only narrows a potential obstruction;
lower stabilizers and rich half profiles have not been
excluded by this result. The finite verification is exact
C++ and Python, with written mathematics, not end-to-end Lean.
