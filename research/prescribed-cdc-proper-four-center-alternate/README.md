# Robust six-mark proper centers with at most four marks per arm

Let a physical marked trivalent tree have six marked leaf classes and
a trivalent separating vertex with no more than four marks in each
incident arm. If every one of the 31 bipartitions of the mark set
requires at least four edges to separate in the marked quotient,
there is an actual nowhere-zero Klein-four flow. No height, order,
or repeat-count bound is used. Along with the earlier <=3 local
certificate and balanced Helly certificate, this exhausts all 69
support-incidence patterns with arm size <=4. In any remaining
robust no-common-edge obstruction, every proper center must
therefore have at least one five-mark arm.

## Branch summaries

The exact branch profile records all feasible marker loads
for stem colour 1. Fork recurrence uses both distinct child
colour orders and the physical XOR of their load tuples.
Each local cap4 cut coordinate records the minimum cost with
outside vertex fixed to side zero (complement gives the other
pin) under the physical fork recurrence. For lower supports
use the previously checked 1/4/70 dominance frontier, whose
representatives have profile subset and cuts at least as large.
The ordinary four-mark exact catalogue holds 2,871 joint
state orbits under all marker permutations, regenerated here
by 77,848,125 exact compositions. It deliberately discards
an attained full load profile. Such a row is absorbing under
any further fork, since translating a full word space by any
nonempty lifted child profile is still full; hence pruning
does not remove any nonfull continuation.

Relabel all four-mark orbits. For each exact labelled profile
combine only the cut vectors into a componentwise upper envelope.
This preserves every actual cut threshold in the safe direction
while leaving exact same-stem flux sets unchanged. We add the
omitted FULL profile with the most permissive cut vector: 4 at
every nonconstant mask, 0 at empty and 1 at full. No periodicity
exclusion is used. There are 9,381 full-support profile rows,
including FULL. Treat lower-support rows as their own exact
catalogue/cut representations; they are indexed in their own
actual supports.

## Terminal exactness

At a center all three stem colours are different; fix them
as 1,2,3 by a common palette permutation. For each global
mask use its restriction to each arm's support, including
constant restrictions. For both outside pins, the sum of
three respective cut costs must be >=4. Clipping at 4 is exact
at this threshold. Restricting to uniquely occurring labels
in an arm gives an immediate prefilter: for any nonempty
subset of such labels, all other arms are uniform on side
zero, so that arm's cut cost for outside zero must be >=4.
No other implication about support or cuts is presumed.

The projected checker chooses a four-support third arm H.
For each fixed pair of first arms, enumerate an exact
conditional paired profile: their loads must coincide on
the two marks missing in H, and their XOR on the first
three visible marks determines the fourth from the known
central total stem 3. No load from two separate witnesses
is combined inside a single branch. For each hidden tuple the
two 64-word bitsets are combined by XOR convolution, and the
result is united over common hidden tuples. If a summand pair
of subsets has total size >64, every target occurs by the
pigeonhole principle, so the whole projected set is full.
A full projected set necessarily hits every nonempty H
profile, permitting early removal. In all remaining cases
intersect true paired-cut eligibility under all 62 checks
with the complement of H rows containing any exact
projected load. A viable nonflow candidate would survive
this test. The direct checker uses 12-bit full physical
marker loads instead, checks all cuts, and then queries
matching 12-bit words; it independently covers the cases
with one or two four-mark arms.

Support patterns assign each mark a nonzero three-bit arm
incidence, sort lexically up to marker relabeling, and quotient
by the six arm permutations. A known 15 patterns have all
arm size <=3; one 4+4+4 pattern has each marker exactly twice,
which is the already verified balanced Helly result
(Prescribed-CDC-Six-Mark-Balanced-Helly). The new checks
exhaust the 31 patterns with exactly one four-mark arm, 18
with exactly two, and the four nonbalanced (4,4,4) patterns.
These counts and the exact query counts are checked in replay.

| Four-mark arms | New patterns | Eligible triples after full-profile screen | No-flow candidates |
|---|---:|---:|---:|
| 1 | 31 | 255018 | 0 |
| 2 | 18 | 150105058 | 0 |
| 3 (nonbalanced) | 4 | 4904359490 | 0 |

The terminal tables use permissive envelopes, so the actual
physical center's load rows are among the tested possibilities.
The shape induction and count reduction use the written proof.
The finite computation is exact external C++, not an end-to-end
Lean formalization. The separate <=3 result has a Lean finite
certificate. No claim is made about any five-mark arm.

## Replay

Run ./replay.sh with GCC C++20, Python 3 and GNU tools.
The prior exact catalogue source is included, not treated
as an opaque input. Its fresh output must exactly recreate
the decimal-digit cut vector input. The top-level runs have
explicit probe limits or timeouts and never turn incomplete
runs into positive results.
