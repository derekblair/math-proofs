# Lean ingredients for the adaptive angular guard and centered cells

The high-tilt proof now has kernel-checked versions of the polynomial and mesh inequalities used by its adaptive guard:

* `angularPoly_minorant` checks the full family of polynomial lower bounds for the original logarithmic kernel, by differentiating the recurrence twice. `angularPoly_twelve_expr` checks the exact degree-12 specialization used by the external replay. `angularQuartic_le_angularPoly` shows that every refinement improves the original quartic minorant on [0,1].
* `angularMeshError_four_panel` bounds the centered angular error integral by the four-panel trapezoid. It derives convexity using the concave square root and convex reciprocal on the positive domain. `angular_rate_coupling` checks the strengthened box-wise relation sqrt(a)≤T_hi/sqrt(n_lo).
* `centerAngle_cell_weight` gives the width lower bound of a centered angular cell from convexity of the arcsine density. `centerAngle_half_gap_le` bounds the radius of each half-cell by an extreme translated interval. These are the analytic width and radius ingredients for replacing the one-sided outward cells of the earlier Lean proof.

Replay: `bash VerifyAngularLocal.sh lake env lean --stdin` on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The stitched digest is `964ac0c085390a2763bff355192cacd1f9c6a460af95c71b32777e559dce8c7b`. The printed results use only standard axioms. The centered finite binomial sum and adaptive rectangle checks still need to be assembled in Lean; no full-conjecture claim.
