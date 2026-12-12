# Sixth size band at height six

Same smallest empty-set-free counterexample convention as [EXCLUDE-S4](../s4/EXCLUDE-S4.md):
minimum number of members and then universe size among all
counterexamples of height at most six. At t=2n+4, |F|=4n+8,
the strict half-majority partner gives p+q≤2 once again.
The following component arguments exclude this size, sharpening
the scoped minimum to 4n+10. This does not prove height six.
The field/scope assumptions, ordinary 12-element theorem and
Vaughan's triple input are the same as in the fifth-band proof.

## p=0

For q=0 trim both single maxima, the balanced width is n+4,
and the zero offset after cancellation gives W≤2(n+4)<3(n−1)
since n≥13. For q=1 only trim the larger single maximum;
the balanced width is again n+4 and the offset at most one
per support point, so W≤3n+6. Its excess over 3n is at most
six, whereas Vaughan gives ≥n−2≥11.

For q=2, let T be the 00 top, m=|T|. The 00 row count is
n+1 and the small singleton width is r=n+3. On trimming the
larger single maximum and any other row A, the same support
count as in EXCLUDE-S4 gives W≤2r+m+|T\A| and W≥3(n+1)+m−3.
Therefore every proper A has |A∩T|≤4. If m≤8 then
W−3(n+1)≤2r+2m−3(n+1)≤19−n, below Vaughan n−1.
If m≥9, joining T to any proper A cannot be a proper row,
and therefore gives the fiber maximum C. Thus each proper
A contains C\T. The union of two proper rows meets T in at
most eight points, so it still is proper. Their family is
union-closed, hence has a maximum and all its variation is
inside that maximum's at most four T points. It has at most
16 rows, but there are n+4≥17 proper rows. The finite-set
argument is the existing [DeficitTwo.lean](../s4/DeficitTwo.lean) proper_fiber_cap.

## p=1

S5-ONE-EXCEPTION.md and its exact Python/pinned Lean checks
cover q=0 and q=1. The linear-slack extension is a different
statement and is not used for the other s5 branches.

## p=2, so q=0

The 00 row count is D=n+1, original single widths r=n+3
and trimmed equal width is R=n+2=D+1. The two separate
local bounds are f00(z)+f10(z), f00(z)+f01(z)≤r: frequency
n+4 in either critical-avoiding half would allow replacing
the partner and give p+q≤1, already excluded above.

- For incomparable both-realized large complements see
  S5-INCOMPARABLE.md and its exact finite replay.
- Zero or one realized large complement and the nested
  both-realized case are in S5-NESTED-AND-ONE.md. The two
  exact scalar replays are one_large_lambda1.cpp and
  nested_both_lambda1_joint.cpp; the latter uses joint
  variable/avoidance incidence and a small distinctness
  refinement when the Q marker is one point.

These cases exhaust p+q≤2. The family reductions are
paper, with exact scalar replay and only partial Lean
verification; there is no end-to-end Lean proof or
priority claim.
