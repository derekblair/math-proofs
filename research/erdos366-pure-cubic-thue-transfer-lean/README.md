# Signed pure-cubic Thue transfer for cubefull consecutive integers

Exact orientation-preserving equivalence between the signed cube-pair equation and a normalized signed Thue point satisfying positivity, x divisible by c, and the radical tests on the recovered cube bases. The input normalization is explicit; for r=B*C², choose d=C, c=B*C, J=B²*C, and for coprime squarefree B,C, c equals radical(r). The equation also has unconditional sign negation on all integer points, distinct from the positive point filter.

The signed cube-neighbor step is algebraic only. It checks both orientations, the explicit Eisenstein ω coefficient, norm multiplication and binary cubic recovery; it does not assert factorization into the multiplier roster, solver completeness, or any full Erdős Problem #366 result.

Pinned Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to the local output directory and installed Mathlib library directories; run `lean -o CubefullThue.olean CubefullThue.lean` then `lean Audit.lean`.
