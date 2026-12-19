# Moment constraints on balanced coordinates in bounded-height families

For a finite union-closed family F of distinct nonempty sets,
let K be any collection of c coordinates occurring in exactly
half of the members. Let p_xy be the fraction of members
containing both x and y. If the inclusion height is at most H,
then for every positive integer r,

    r c² 2^(−2r) ≤ H [c 2^(−r) + Σ_(x≠y in K) p_xy^r],

where the sum counts ordered pairs. No assumption that
K contains all balanced coordinates, or that the family is
a minimal Frankl counterexample, is needed.

Draw r independent uniform members, with replacement.
For an index i, let Z_i count the coordinates in K present
only in the i-th chosen member. Each coordinate contributes
with probability 2^(−r). Both x and y contribute to Z_i
with probability p_xy times the (r−1)-st power of their
joint absence probability. That probability equals p_xy
because both marginals equal one half. Hence the quantity
in brackets is E[Z_i²], while E[Z_i]=c 2^(−r).

If s chosen members have private coordinates, their
private witnesses show that the successive unions of
those s members in any order make a strict chain of s
nonempty members. Thus pointwise at most H of the Z_i
are nonzero, so by exchangeability r Pr[Z_i>0]≤H.
Cauchy–Schwarz on the nonzero support gives
(E[Z_i])²≤Pr[Z_i>0] E[Z_i²], proving the inequality.

At height six, take r=7. For any subset of balanced
coordinates with every pair co-occurrence p_xy≤1/4,
the inequality yields 7c²≤6(c²+127c), so c≤762.
Equivalently the graph on balanced coordinates joining
pairs with positive covariance has independence number
at most 762. More generally it forces
Σ_(x≠y) (4p_xy)^7 ≥ 7c²/6−128c. These are necessary
conditions on the whole pair spectrum, not Frankl's
strict-majority conclusion. A way to force an extensive
weakly correlated subset in a minimal height-six
counterexample remains missing. The source for the
minimal-counterexample and critical parity context is
Tian, arXiv:2608.25147v1, sections 2.1–2.4.

Lean verifies the finite integral support Cauchy bound
and the 762 threshold in PrivateMoments.lean. The
probability and family adapter are currently paper proof.
