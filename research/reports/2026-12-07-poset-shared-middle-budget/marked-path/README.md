# Sharp even-cardinality bound for marked order events

Research checkpoint, December 7, 2026. This is a paper-level
consequence of the directional shuffle bound with an exact replay
and separate machine review. No new Lean certificate, human
validation, or priority claim. It does not solve the 1/3–2/3 conjecture.

## Statement

Write H(d) = binom(2d,d). Let P be any finite poset, L a uniformly
random linear extension, and S a set of m marked elements with
incomparability degrees d_1,...,d_m in P. If a relative-order event
on S is feasible, its probability is at least
`prod_i H(d_i)^(-1/2)`. In particular for D-thin P the lower bound
is H(D)^(-m/2). For D>=1 and **even** m this uniform bound is sharp,
including for a single designated marked total order. For D=0
every feasible relative-order event has probability one.

This improves the generic positive marked-event estimate in
[Aires–Chan–Pak–Panova v2, Lemma 3.1](https://arxiv.org/html/2609.30888v2#S3)
in its exponential dependence on range and gives exact sharpness
for even numbers of marked elements. PR [#125](https://github.com/derekblair/math-proofs/pull/125)
already develops a conditional-merge method for antichain orders.
The new ingredients here are using each marked anchor's degree
only once across two comparisons and applying the central-binomial
inequality.

## Proof

Choose an extension accepted by the event, and let
a_1<...<a_m be its marked order. It suffices to require this entire
order. Impose the consecutive comparisons from left to right,
conditioning at each step. The conditional measure is uniform on
the extensions of the transitive closure Q after the imposed
comparisons. If a comparison already holds, its multiplier is one
and both associated charges are zero.

If a_i and a_(i+1) remain incomparable, apply the merged
[directional shuffle bound](https://github.com/derekblair/math-proofs/pull/122)
in Q. Let B_i be the upper blocker group, charged to the left
anchor a_i, and A_i the lower blocker group, charged to the right
anchor a_(i+1). The corresponding denominator is
binom(|A_i|+|B_i|, |B_i|). Both groups are subsets of the charged
anchor's original incomparable neighborhood. For an interior
anchor a_i the preceding charge A_(i-1) is below a_i once the
preceding comparison is imposed. The subsequent group B_i must
still be incomparable to a_i. Thus the two charged groups are
disjoint. Altogether the charge at a_i is at most d_i.

Vandermonde and Cauchy–Schwarz give
`binom(s+t,s)^2 <= H(s)H(t)`, since
`binom(s+t,s) = sum_j binom(s,j)binom(t,j)`
and the sums of squared vectors are H(s) and H(t). Also
`H(s)H(t)<=H(s+t)`: choosing s elements from a fixed 2s-block
and t from a disjoint 2t-block is one subset class among all
(s+t)-subsets. Multiply the squared edge denominators, group
the terms by charged anchor, and use monotonicity of H to obtain
a denominator squared of at most `prod_i H(d_i)`.
Any event determined by the relative order on S contains some
feasible total-order class, so the result follows for the event.

For even m, take the ordinal sum of m/2 blocks, each a union
of two disjoint D-element chains. Mark the top element of the
first chain and the bottom element of the second in each block.
Prescribe the top-before-bottom order in each block. Exactly one
of the H(D) interleavings in each block meets its condition.
Blocks are ordered independently, and every vertex has exactly
D incomparabilities. This attains the lower bound.

For D>0 the same equality forces a perfect matching of charged
adjacent pairs: central-binomial multiplication is strict when
both charges at a vertex are positive, and equality in Cauchy
requires the two charges on an edge to be equal. It follows in
particular that equality in the uniform bound cannot occur for
odd m. With the equality characterization in #125 one can go
further: every active pair must have an exact D-by-D shuffle, so
its union is a module with cross-incomparability. Degree
saturation forces each side to be a chain and each outsider to
be outside the module in the ordinal order. Induct on the active
pairs: earlier changes are within ordinal blocks, so these
ordinal factors are already present in the original poset. Thus
the equality structure for a designated even marked order is
exactly the two-chain factors above, with unmarked ordinal gaps
allowed.

## Integer program for the odd relaxation

Write u_i for the outgoing charge at anchor i. Because each
edge factor is coordinate-wise nondecreasing we may saturate
the budget in the numerical relaxation and use incoming
D-u_i, with endpoints u_1=D and u_m=0. This removes the poset
restrictions, so an exact optimum of this program is only an
upper bound on actual repair denominators. Its transfer is

    S_next(v) = max_{0<=u<=D} S(u) binom(D+u-v,u).

Let W(u,v)=binom(D+u-v,u). The odds
W(u+1,v)/W(u,v)=(D+u-v+1)/(u+1) decrease with v. Hence the
greatest maximizing u is nonincreasing as v increases, even
after multiplying each row by S(u). Divide-and-conquer row
maxima compute each transfer in O((D+1)log(D+2)) oracle
evaluations of an exact integer entry, versus the dense
quadratic transition. This is a bound in oracle evaluations,
not a bit-complexity claim or a general extension-counting
speedup.

The odd defect need not be one isolated triple in the **numeric
relaxation**. At D=20,m=5, outgoing charges (20,6,11,13,0)
give 127078253169663192388992000, exceeding one pair times
the optimum triple product 124434464953034627875984500.
No assertion is made that a poset realizes this budget vector
or that the odd bound is sharp.

## Evidence

Run `python3 replay.py` (standard library). The saved replay
compares dense and monotone exact DP, enumerates marked orders
of literal small posets and tracks each anchor's charged sets
during conditioning. The earlier shared-middle budget report
is the three-anchor specialization with a sharper single-triple
denominator than the general central-binomial bound. The
separate assistant reviewer checked the inequality, even
sharpness and equality argument and searched the primary
paper and prior repository reports; no matching statement
was found in that limited pass. No priority or authorship
claims; no private traces included.
