# Proper descendants of a fully dirty narrow six-mark branch

For an actual rooted trivalent marked tree, write F for the exactly attainable
six-marker loads with the stem fixed to A in the nonzero colors A,B,C of the
Klein group. A present mark is dirty if at least one load has zero there.
A profile is K-free if it has no translation period of both A and B supported
on any pair of distinct marks. Assume the full six-mark profile F is K-free,
all six marks are dirty, and |F| <= 256. Then each **actual proper-support
descendant** has width at most the corresponding number:

| Descendant support size | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Maximum permitted width | 1 | 3 | 7 | 21 | 64 |

This is a necessary restriction, not a proof that F cannot exist. It is valid
at any depth, with no comb assumption, no cap clipping and no physical
robustness assumption. For a robust no-flow six-mark quotient, the known
merge-pair reduction implies K-freeness of every branch, making these bounds
usable in the fully dirty narrow-comb lane. Branches that remain partially
clean need separate coverage. None of the search output settles six marks.

## Slice and clade principle

Let Q be a descendant with support S. Fix any exterior load tuple e on marks
outside S attained at the ancestor. Hold fixed the actual flow colors outside
Q from a realization of e, including the stem color entering Q. Vary colors
inside Q. The resulting ancestor e-fiber contains a palette recoding and
translate of all of Q. Thus |F| is at least |Q| times the number of exterior
tuples. On the model obtained by coalescing S to one distinguished mark 0,
these tuples biject with the whole projected profile (the missing load is
forced by total A). The projection is exact by retaining the same tree and
relabeling, and may introduce periods; neither raw projection enumeration
drops periodic states.

If the distinguished coalesced mark is clean in that projection, the exact
scalar/clade criterion says all its leaves, and no other leaves, lie in some
rooted descendant P. It contains Q, since clades are nested or disjoint. All
other context branches are disjoint from S, so dirty conditions on S are
unchanged from P to the original root: only palette recodings affect them.
Thus P is wholly dirty. Any descendant of a K-free profile is K-free because
two independent pair shifts are transported by palette recodings and are
preserved by sum and union. The scalar/clade criterion is the prior exact
two-group lemma (a zero-missing scalar projection on a present mark iff its
complete leaf set is the leaf set of a rooted subtree); it can alternatively
be proved by inducing on the six-state scalar table in NarrowAncestor.lean.

One mark has width1; on two marks the four-load profile has a pure pair
period, so width at most3. For support four, width >=22 implies projection
onto three marks has width <=11. The exact unrestricted 83-state closure has
minimum12 with all three dirty and minimum8 when both exterior marks are
dirty. Therefore the grouped mark is clean. The K-free all-dirty P on four
marks needs width at least36 (complete proper-four generation), hence ancestor
width >=8*36=288, impossible.

For support three, width >=9 implies projection onto four marks has width
<=28. The exact unrestricted width<=32 four-mark catalogue has no fully dirty
profile below32, and no profile with the other three dirty below24 (the
latter verified by the separate unrestricted cap25 scan). Thus the grouped
mark is clean and P needs at least12 (unrestricted proper-three minimum),
giving >=24*12=288. Only width8 remains:
- If the projection is not fully dirty, the same clean-group contradiction
  applies. Otherwise it has width32 exactly by the slice bound.
- A K-free support-three profile at width8 has one orbit and three labelled
  possibilities. For each, different stem-color recodings are not translates
  of one another, by exact enumeration of all 64 translations on three marks.
  As ancestor width <=256 and 32*8=256, each exterior fiber is exactly the
  translated recoding from every context assigning that exterior tuple.
  Hence that exterior tuple, equivalently the projected load, determines the
  incoming stem color at Q.
- In the projected tree replace Q by a designated mark-0 leaf. Its actual
  color is that entering stem, and replacing Q preserves the coalesced loads
  by total-color conservation. Enumerate exact joint profiles of (projected
  load, designated leaf color). At a fork use L,R in one orientation and R,L
  in the other, applying the corresponding palette recoding to that leaf
  color as well. If a profile is nonfunctional over loads, two distinct leaf
  colors with the same load remain so in an ancestor by fixing its other
  branch and palette choice. Width also cannot shrink. Thus completely
  enumerate only functional states over <=32 loads. There are 256 S3-orbits,
  677,376 joins, and no full all-dirty terminal in any of the three labelled
  projections. The independent unsymmetrized replay finds 1,296 labelled
  pointed states, 3,429,216 joins and zero terminals.

For support five, suppose Q has width >=65 and omits i. Its exterior scalar
has at least three values because i is dirty and the actual root also uses
other marks. Four values are impossible by the slice bound. Thus its scalar
mask is 13={0,B,C}. Read the exact table of scalar forks backwards along the
path from the root down to Q, whose initial scalar is 1={0}. The carried
branch always has at least one other mark, so its scalar is never 2={A}.
The only allowed transitions to {1,12,13} are 1->1 with side mask1,
1->12 with side mask2, 12->13 with side mask2, and 13->13 with side mask2.
Consequently all side branches since the first inclusion of i are purely
mark i. Let P be the last branch along the spine omitting i. It has the other
five marks, is dirty at each of them (all subsequent additions only recode
them), and width <=85 by the exterior slice bound. The exact K-free width85
five-mark closure excludes this. It contains 2,220 orbits/196,620 labelled
states, including 539 proper-support seed orbits and 1,681 full orbits. Full
orbit counts by dirty count 0..5 are 3,158,911,596,13,0. Generation and a
different independent closure verifier are supplied. The orbit procedure
checks canonical first against every relative labelling of second. The
independent 16-row bitmap checker does not use the producer's nonmono growth
skip. Pruning ancestors over the width or containing a pure pair is safe by
monotonicity and pair-period propagation.

## Replay and scope of Lean

Run `LEAN=/path/to/lean ./replay.sh` with Python 3, C++20, GNU utilities and
Lean 4.27.0. The arithmetic and scalar transition/backwards induction are
ordinary kernel-elaborated Lean without native tactics. Finite bitmap
catalogues are exact C++/Python computations with independent closure
replays, not Lean theorems asserting their result. The source-only replay
regenerates the width85 catalogue and validates its SHA256 digest and counts.
The wider width128 generic-disjoint seed investigation is not claimed
complete; a separate bounded run stopped after 350,000,000 candidate joins.
