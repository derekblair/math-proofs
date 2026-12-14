# Fifth size band in the height-six Frankl problem

**Theorem.** In the same smallest-counterexample setting as
[EXCLUDE-FLOOR.md](../EXCLUDE-FLOOR.md) (strict majority, nonempty members, height
at most six, minimum member count then universe size n),
the size 4n+6 is also impossible. Together with the four
previous exclusions, the lower bound becomes 4n+8.
This is not the full height-six theorem. The proof combines
paper reductions, verified Lean sublemmas, and exact scalar
censuses, not an end-to-end Lean formalization.

At t=2n+3, choose a critical x and an undominated strict
majority y in the family avoiding x. As in the preceding
paper, N11=n−1+p, N00=n−1+p+q with p,q≥0 and p+q≤2.
Every principal complement has size≤2 by
[PRINCIPAL-COMPLEMENTS.md](../PRINCIPAL-COMPLEMENTS.md). No member can have fewer than
three points. The 12-element theorem for the ordinary
half-threshold version, applied after adding the empty
set, implies n≥13.

## No exceptional F11 member (p=0)

- If q=0, trim both singleton-fiber maxima. Equal sample
  size is n+3 and cancellation gives W≤2(n+3), less than
  the required 3(n−1).
- If q=1, trim the larger singleton-fiber maximum. Equal
  size is n+3 and deficit cancellation allows one per
  support coordinate, so W≤2(n+3)+n−2=3n+4. The Vaughan
  incidence bound for n distinct 00 members gives excess
  at least n−4+ceil(m/3)≥n−2 with m its top size, >4.
- If q=2, let d=n+1 be the number of 00 members, m their
  support size, r=n+2 the smaller singleton-fiber size.
  Remove the top of the larger fiber and any proper row A
  of that fiber. On the 00 support the complement counts
  lose only the A contribution; after equalizing the two
  sample sizes the pointwise charge is at most one plus
  the indicator of T00\A. The actual cross cap is two, so
  W≤2r+m+|T00\A|. The 00 top alone implies W≥3d+m−3.
  Thus |T00\A|≥n−4, hence |T00∩A|≤2 for every proper A.
  Fix such an A. For each G∈F00, its union with A belongs to
  the larger singleton fiber and contains at least three
  points of T00, so it must be that fiber's maximum.
  Consequently every G contains T00\A and varies on at
  most two remaining points, giving d≤4, impossible.
  DeficitTwo.lean checks the last cardinality argument.

## One exceptional F11 member (p=1)

q=0 and q=1 are the complete list. ONE-EXCEPTION.md proves
these branches, including unrealized or small blocks and
attached blocks, with an arithmetic/Lean replay for the
remaining scalar finite range. See REPLAY.md.

## Two exceptional F11 members (p=2)

Then q=0 and y is critical. For either chosen coordinate,
local occurrence in its avoiding half is at most n+2:
a frequency at least n+3 would yield a replacement
undominated strict-majority partner with p+q≤1, already
ruled out for arbitrary such partners by the cases above.
This justifies the two separate local incidence caps
used in the following proofs.

- Zero or one actual cross complement of size≥3:
  ONE-LARGE-REALIZED.md, including the nested other block
  of size two if it is actually realized. For the sole
  large atomic block there is an exact scalar finite
  calculation in one_large_realized.cpp.
- Two actually realized large complements, incomparable:
  INCOMPARABLE.md, ASYMPTOTIC.md, FINITE-METHOD.md and the
  independent attached/atomic exact replay.
- Two actually realized large complements, nested:
  the gap≥5 argument in ONE-LARGE-REALIZED.md; for smaller
  gaps, NESTED-BOTH.md and nested_both_final.cpp.
  This census exhausts 13≤n≤511 and finds zero scalar
  profiles; its analytic argument treats all n≥512.

These alternatives exhaust p+q≤2. The bound is scoped to
a smallest counterexample under the given convention.
It neither rules out non-minimum families of the same
sizes nor asserts a new general lower bound for Frankl.
