# No K-free fully dirty exact six-mark profile at width 256 or less

**Theorem.** Let a rooted trivalent marked tree use all six marks.
Take its exact normalized Klein-four load profile: tree edges get nonzero
colors, the three colors at each fork are distinct, the incoming stem
has fixed color A, and a mark's load is the sum of the colors on its
pendant edges. A marker is dirty if that coordinate can be zero.
If the profile has width at most 256 and all six markers are dirty,
the profile has a pure two-marker period (it is invariant under both
independent palette translations of a pair of markers).

Equivalently every K-free narrow six-mark profile has a clean mark. In
fact a narrow K-free full-support branch cannot contain a full/full fork
anywhere, even if it is not itself fully dirty. This is a finite structural
result for exact tree profiles, not a solution of the six-mark conjecture,
not a claim about all wider profiles, and not an ambient cut-robustness
claim. No subset replacement, projection, or cuts are mistaken for an
actual exact profile.

## Inputs and reductions

We use the checked Proper Ancestor Gates result: under a fully dirty
K-free width-256 target, actual proper descendants obey the width caps
1,3,7,21,64 according to support size. Pure pair periods propagate
upward: every palette map preserves a full pair subgroup, and so do
sums and unions of its invariant sets. Width is nondecreasing upward
because holding a sibling coloring and stem gauge fixed embeds an
affine copy of the child profile. The center's exact scalar table says
a present mark is clean exactly when all its leaves form a rooted clade.
Consequently a full/full fork is fully dirty (the two full child subtrees
both contain that mark and also contain other marks).

The earlier pointed gate says every proper-five descendant Q omitting
mark i forces full scalar at i at a fully dirty width-256 ancestor, and
the actual width is at least 4|Q|+2d(Q). Here d is the minimum extra
size of a union of two different stem gauges of Q over all translations,
independent of which gauge pair by S3 symmetry. The phase classification
and proof are in the Basal–Mono packet; ordinary Lean TwoMarkerTip.lean
checks the entire small pointed closure and its reachability condition.
The generator enumerates 503 exact proper-five profiles and independently
audits that 333 satisfy the gate. The proper-one through proper-four
catalogues contain 1,2,5,33 respectively.

The basal census tests 56,708,885 relative joins for a first-full fork
and retains 10,823 exact viable continuation orbits. The complete search
covers every canonical proper side profile and every relative relabeling,
as documented in the earlier Basal–Mono packet. Potential clean states of
width256 or width255 with at least two clean marks cannot lead to a narrow
fully dirty result at a unary attachment: a K-free nonmono move grows by
at least two; a width-preserving mono move fixes the profile; a mono
growth may change only its own marker. Retaining all other clean states
is essential. The complete counting of the basal stage is independent
of the later preliminary UNKNOWN search in search.cpp.

## Complete arbitrary-depth comb closure

A comb starts at a first-full basal and repeatedly attaches one proper
branch. Group exact offarms by the six local scalar masks. For each
current full branch and scalar coordinate, the output fibre at a given
value contains a translate of every compatible input fibre for either
orientation. Sum each maximum over projected outputs for a sound lower
bound (one coordinate suffices to reject). For the exact fork, memoize
every shifted full left-palette bitmap and its reflected partner;
union these over all right-palette points of the side branch. Partial
union permits early exit only after exceeding 256.

Complete worklist: **29,616 exact viable full orbits**, **843,047,646**
explicit cache joins, **62,548,992** scalar-bucket probes, and
**3,875,847,330** skipped literal joins by the scalar lower bound. No K-free
fully dirty target was seen. The catalogue is sorted and pinned by hash
9390795eeca13f2a4dd468d3b6c1bb9ffbebaa0696071e37a28fae403d5d0efc.
A prior separate search used 21 optional cardinality skips; this replay
does NOT use them and checks those 21 forks explicitly. In particular
the earlier support-four-only tail constraint is removed.

## First full/full fork at arbitrary tree shape

If a narrow K-free branch has a full/full fork, choose a deepest one;
both children contain no further full/full fork and hence are combs.
This exact tree-shape reduction and monotonicity of the profile fork
under subset inclusion are ordinary Lean theorems in FullFullReduction.lean
with the finite certificates supplied as hypotheses. The support caps and
pointed-five gate apply using this fully dirty narrow fork as ancestor,
even if the original root was not dirty. The children's profiles
are in the viable comb catalogue: each qualifying child has width at
most 240 by the following arithmetic, hence no width255/256 boundary
discard can affect any of their ancestors.

For aligned exact children X,Y, the oriented sum of L(X) and R(Y) is a
subset of the fork. Their affine ranks are each at least 9 by the prior
graphical affine-span theorem. If that sum had width at most 256 and
translation stabilizer H of size h, Kneser gives the quotient-coset bound
M >= (max(ceil(|X|/h), 10-log2 h)
      + max(ceil(|Y|/h), 10-log2 h)-1)*h.
Indeed mod H the rank drops by at most log2 h and an affine rank r needs
r+1 points. For h=32,64,128,256 this lower bound already exceeds 256.
Larger h cannot divide the sum size. Thus h in {1,2,4,8,16}, widths sum
at most 272, and each has width at least 32 by the exact comb catalogue,
forcing each at most 240. The width arithmetic is also in Lean.

All 22,317 comb profiles of width at most 240 admit explicit S6
relabelings of a contained member of a 1,762-profile inclusion-minimal
basis. This subset cover is verified independently using literal
sets of point indices and an explicit relative permutation for each
row. Only the property "fork width exceeds 256" transfers from a lower
basis; a periodic smaller fork by itself would not suffice. Indeed every
lower-basis pair, under every relative relabeling, has width >256:

- 91,314 width-compatible orbit pairs after the Kneser bound.
- 918 ruled out by one-coordinate fibre maxima, 89,406 more by exact
  two-coordinate histogram fibre maxima and relative-label constraints.
- 712,800 remaining placements were checked by the exact bitmap fork;
  none had width at most 256, even before asking if the output has a period.

A second terminal audit uses threshold-layer summation of the same valid
two-coordinate bounds, checks all allowed relabelings without the
original recursive placement method, then evaluates the remaining
712,800 forks by direct literal pairwise XOR, not the bitmap cache.
It checks the same 91,314 pairs, 19,944,720 relative placements after
its own first probe, and 3,127,546 separate projection bounds.
No lower-profile period is used to exclude an upper profile.

Thus no qualifying first full/full fork exists. A fully dirty narrow
profile with no such fork would be a comb and was ruled out above.
The all-shape conclusion follows.

## Conditional common-core shape consequence

In a robust no-flow six-mark quotient all rooted branches are K-free by
the established merge-pair argument. The common core I consists of edges
with all six marks on both sides. Let B be its branch-vertex tree: keep
the genuine degree-three vertices of I, suppress paths between them,
and remove leaf stubs. If B had two degree-three vertices x,y, cut a
common edge on their connecting path. In each rooted half, the respective
vertex x or y has two outward directions reaching another genuine core
branch. Each of those four outward rooted profiles contains a full/full
fork, so each has width at least 257 by the theorem and monotonicity.
The prior two-input Kneser-majority lemma combines any two such full
profiles into a profile of width greater than 512, and any intervening
forks preserve that lower bound. Thus both profiles at the separating
common edge have width >512 in the same 1,024-load normalized space;
they intersect, contradicting no-flow. Therefore the branch-vertex tree
of such a no-flow quotient is a path or a subdivided tripod
(with the empty and single-vertex cases allowed). This uses the robust
merge theorem only in this corollary, not in the exact local theorem.

## Verification and replay

Use C++20, Python 3, GNU tools and Lean 4.27.0. Run
`LEAN=/path/to/lean ./replay.sh` to regenerate all catalogues, run the
complete closure, verify hashes, and execute both independent terminal
checks. The operation may take several minutes. When the exact full
catalogue from the source replay is already available, use
`./replay.sh --cache /path/to/catalogues`: this separately verifies
the exact comb catalogue checksum and reruns the complete inclusion
and terminal checks without the upstream worklist. Cached mode needs
only COMB.out from that directory. Neither mode consults third parties.
Lean checks the small pointed closure, arithmetic and the abstract
all-shape reduction; it does not elaborate the full C++ catalogue into
a Lean theorem of finite enumeration.
