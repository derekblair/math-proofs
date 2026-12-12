# Six marks at a (2,5,5) common center: exactly one large H arm

This companion uses the distinct published/checkable ingredients:
the small two-label catalogue and both-no-H proof in SMALL-255.md;
the independent two-H local gluing theorem; the five-mark relative
balanced-load theorem (unconstrained stem); and the exact ordinary
five-mark thin and first-rich-birth catalogue with clipped cut
upper envelopes. We do not assume a pinned stem in the relative
five-mark theorem.

At the central trivalent vertex, use stems (A,B,C)=(1,2,3).
The large arm with a complete H (horizontal row) has its private
mark x and the non-H large arm private mark y. Each supports the
same other four marks. The small arm has support {x,y} and its
three nonfull shape rows can be oriented as follows:

- mode 0: x loads {A,B}, costs at x,y (1,1);
- mode 1: x loads {0,A,B}, costs (2,1);
- mode 2: x loads {A,B,C}, costs (1,2).

Its y load is C plus its x load for every row. The full small case
is already solved by merge and restore. The non-H arm is thin or
a first V-only birth. For its exact profile and small mode, the
possible set M for the H arm is all normalized profile points
that cannot match any small option and any opposite row. Compare
the exact physical four-common-coordinate loads as in the
no-H packet. In a noflow all actual H-arm points lie in M.
Since actual normalized profiles are tau-invariant, intersect
the target with its tau image. If M has no complete H, reject.

Use a necessary relative-merge test on this maximal allowed mask.
Let D be the total balanced six-mark load set obtained by
combining M, the actual non-H catalogue profile, and the small
shape, with the three fixed central stems. For any label pair ij,
merging them retains robustness; by the FIVE-MARK relative
theorem, every balanced merged-mark load is attainable. Normalize
its three actual stem colors by one global palette permutation.
Consequently Pal(D)+K_ij must cover the entire relative balanced
space, where Pal is the union over all six palettes and K_ij
consists of adding the same arbitrary F2² value to i,j. Here D
is a conservative superset of the actual attainable load set,
since M contains every possible actual H half profile by
necessity. So failure of the test excludes the target without
requiring any relative result for a fixed stem.

For each complementary cut pair on five labels in the H half,
use both choices of the sixth mark's side. Each global mark cut
has cost at least four, and for either choice of central side
the branch costs add. This yields a conservative lower demand
on the two coordinates of the unknown H half's rooted cut
vector after subtracting the reported upper envelope for the
fixed other branch and the exact small cost. The two choices
of the additional mark impose conjunction. Different cut pairs
can be processed independently, relaxing consistency safely.

## A backwards branch computation

An unknown rich half satisfying a target has either a first
rich birth at its root or exactly one rich child and one thin
child. Two rich children would fork to a full five-supported
profile, which matches by merging that support in the actual
tree and restoring its loads in the full profile. No profile
with a pure pair period needs to be considered in a genuine
noflow, by the same verified smaller-mark merge argument.

For an exact thin twig G, a rich child F, and target M for the
parent, the exact inverse condition is
 F subset {x : for every y in G, Lx+Ry belongs to M and
                              tau(Lx+Ry) belongs to M}.
This follows directly from the normal two-orientation union
fork map. Our targets are tau-invariant so the code can compute
an intersection of xors of M, then apply the inverse palette
and also intersect the result with its tau image. All these
inverses weakly decrease mask cardinality, and masks with
neither complete H nor complete V are impossible for the rich
child.

For each of the 3796 exact ordinary thin orbits, choose a
representative stencil of maximal available size contained in
its profile, among the 18675 labeled inclusion-minimal
stencils with its same support from the catalogue. Stencils
are lower colors, not physically realized twigs with their
envelopes. Aggregate upper cut pairs from profiles assigned
to that stencil and transport under all label permutations.
Every true thin twig is covered by a lower-color,
upper-cut stencil. Replacing G by a subset can only enlarge
the set in the inverse condition.

For paired cut costs, let x,y be child-cost sums in the two
complementary directions. Parent entries are
  p=min(4,x,1+y), q=min(4,y,1+x).
For a,b in 0..4, requiring p>=a and q>=b is exactly requiring
x>=max(a,b-1), y>=max(b,a-1). Subtract each twig upper
alternative from these two costs to get a lower requirement
on the rich child. Use Pareto-minimal demand alternatives;
the program stores them complemented around (4,4), enabling
the same 18 upper table IDs as ordinary cut envelopes.
All actual paired entries differ by at most one, so a lower
requirement (r,s) can be tightened by raising its smaller
coordinate up to the larger minus one. This preserves every
possible actual solution. Taking alternatives across separate
cut pairs independently is conservative.

The backwards process relabels the five local marks together
with their bounds. It follows the only rich lineage until a
first rich birth and keeps monotone conservative requirements.
The only possible cut-fixpoint cycles have equal mask size;
iterate each equal-size block to stability. A terminal initial
state requires an actual H birth. A terminal state reached by
at least one inverse allows either H or V rich birth. The
literal exact catalogue checks F subset M and compatible cuts
for every potential labeled birth. The least full-axis anchor
index of F must occur in M, supplying a complete search index.

## Complete terminal result

The non-H and small branches give 8182 labeled seed rows having
an available H permit. The relative palette test leaves 7073,
or 3073 canonical target masks. The exact backwards closure
has 14582 masks, after 95672025 candidate stencil probes;
the color/cut demands saturate as logged. The terminal test
compares 7520132733 literal birth and target pairs, of which
21535 pass exact color containment; none pass the conservative
cut demands, whether direct or after any number of inverse
steps. Thus the exactly-one-H support case is impossible in a
robust obstruction.

Together with BOTH-NO-H and BOTH-H, every (2,5,5) support pattern
at a common six-mark center admits a flow. This does not settle
the (3,5,5), (4,5,5), (5,5,5) patterns or patterns with an arm
using all six marks. The prior (3,4,5),(4,4,5),(4,4,4) results
are separate packets.

Independent controls verify all 324 complementary cut/demand
table rows by literal feasible rooted cut vectors and replay
24 mixed positive/negative relative-target decisions via
explicit F2² tuples and all 15 pair projections. Ordinary Lean
proves the abstract inverse fork, lower twig preservation
and exact cut equivalences. The full finite search is C++,
not claimed verified end-to-end in Lean.
