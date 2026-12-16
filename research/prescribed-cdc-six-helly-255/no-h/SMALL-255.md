# Six marks, (2,5,5) common center, neither large arm has a complete horizontal row

Fix three stem colors (A,B,C)=(1,2,3) in F2². The two large arms
contain four common marks W; arm 1 has the fifth mark x and arm
2 has y. The small arm uses exactly {x,y}. This is forced by
total six marks, support sizes (2,5,5), and every mark in at
least two arms. Normalize the local fifth coordinate to be x or y
in its own large arm. The chosen small stem is C.

The exact rooted four-mark catalogue can read two-label support
profiles by treating omitted labels as inactive. Besides a full
profile (which solves this configuration by merging x and y in
the real tree and restoring their individual loads), it shows:

- first-label loads {A,B} under stem C, singleton cut costs (1,1);
- first-label loads {0,A,B}, singleton costs (2,1), or the swap of
  x,y, which also changes the three first-label loads appropriately.

The small cost with neither label on the other side is zero; with
both switched it is one. This also follows from a single stem
separating that complete arm. For the asymmetric case assign x to
be the label with cut cost two by interchanging large arms and
the global stem colors A and B if necessary. The small other load
always equals C+x-load.

By hypothesis the two large arms lack complete H. Each is either
thin or a V-only first rich birth, because every inherited-rich
five-supported profile is H. Hence both are in the already audited
literal 3796 thin and 48011 birth ordinary five orbit catalogue.
For every colored profile, retain each orbit relative to its marked
private coordinate, then all 24 relative common-coordinate
permutations for the second arm.

For each allowed small first-label load t, form a 64-bit slice of
arm 1 at x-load t, and arm 2 at y-load C+t. Cells store the actual
F2² loads of the first three common marks. The fourth common load
is forced by total conservation. The two forced totals agree:
A+t=B+(C+t), since A+B=C. Thus the two inner bitsets intersect
if and only if this small choice gives a full zero-load coloring.
Selecting the small options and both palette assignments is already
accounted for by standard normalized tau-invariance and the stems
A,B,C fixed globally. For each literal candidate a pigeonhole
test using slice cardinalities may certify intersection early.

For a robust tree, each nontrivial complementary pair of mark cuts
has costs at least four on both choices of which side contains the
central vertex. These costs sum the three arms' clipped costs with
fixed center side. Supply an actual small cost and conservative
upper complementary-pair Pareto envelopes for the two large arms.
The singleton x/y cuts immediately require large-arm costs at
least (3,3) or (2,3) for the cases above, respectively. Further cut
pairs are tested exactly against the conservative envelopes.

Of the input 12445 eligible ordinary no-H orbits, 38806 marked
private-coordinate shapes pass at least the cutoff two, and
10153 pass cutoff three. Mode (1,1) compares 51546781 pair orbits
(arm exchange valid in this symmetric case), 457470496 actual
relative-label joins after the cardinality filter; 285 lack color
matches, none cutpossible. Mode (2,1) compares 393997318 pair
orbits, 2679980478 actual variants after the cardinality filter;
3279 lack matches, none cutpossible. Thus all roots in the
specified two-no-H subclass flow.

This is not the general (2,5,5) case. Both-H is a separate
analytic result. With exactly one H, keeping only lower H/V
anchor sets produces false-positive relaxed terminals and does
not finish. No full six-mark statement is made.
