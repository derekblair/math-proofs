# Finite scalar bridge for the fixed-defect analytic tails

This addendum improves explicit scoped cutoffs in the analytic defect-tails proof. It does not cover any unbounded growing middle set of defects or give a whole near-dyadic cutoff.

For each fixed r=2,3,4 use the same per-base mark exponent M_r(d) and the same clean dyadic exponent as in the analytic proof. Rather than demand a uniform algebraic threshold on d, mark a rank as funded exactly when all three simple scalar tests pass:
1. d≥6 and N−e≥l+2, for half-good tuples, with b=a−2r, e=b−d, N=d(d+1)/2, l=2r+2;
2. d²+11d−9(a−2)−23≥3, for a factor-eight old-four allocation;
3. lN−2le−d²−l²−3≥M_r(d)+3, for factor-eight l-tuple allocation.
At every other rank raw enumeration gives log bound d b(b−d)/2+M_r(d). Taking the maximum of these integer exponents and adding ceil log₂ of the number of unallocated ranks proves the absolute residual bound. There is no inspection of actual groups or unsupported asymptotic use, and no variable-center exception needed for this scalar bridge.

The linear-defect upper can safely use 3log₂(a+1)≤a/8 for all a≥232: upper-bound the left by three times the binary length of a+1, verify at a232 and its next dyadic jump, then use monotonicity between jumps and doubling at subsequent ones. The prior linear high-exponent comparison now follows from (413/108000)a³>(7/8)a²+(17/8)a+8, checked at232 and increasing after dividing by a². Hence use high absolute log (281/4000)a³+(7/8)a²+(9/8)a+3 in the bridge.

Use the pinned old-low uniform scalar from a207–325 and the published analytic old-low bound for a≥326. Its rank funding remains unchanged outside overlap ranks: by test 2, all overlap ranks give the old source the required factor eight. The main clean rank k₀ satisfies the same old-four slack (at these exponents k₀≥(2a+1)/3, trivially plugs into d²+11d−9(a−2)−23≥3), and any new demand sharing that rank was separately tested. Then integer/rational comparison with Q(a+2)−1, allowing both the number of residual families and a factor eight in the main pool, establishes these exact simultaneous bridges:
* a=232–325 for r=2,3 plus old low and linear high, minimum bit margin 22306/125;
* a=631–1023 adding r=4, minimum bit margin 1183.
Together with the earlier unbounded proofs these lower the scoped cutoffs to a≥232 for old plus μ4/6 plus high, and a≥631 if μ8 is also included. They do not solve the whole comparison on those ranges. The broader independent sublinear a≥16384 theorem remains unchanged.

The script checks all proposed inequalities exactly and pins the prior low controller by SHA. It also reports the last scalar shortfalls at a181,231,630 for the individual fixed-r envelopes; these are failures of this conservative counting criterion and not counterexamples.
