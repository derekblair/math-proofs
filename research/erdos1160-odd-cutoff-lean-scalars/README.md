# Erdős #1160 scalar checks

The kernel checks the rational bound comparisons for every integer m=248 through 268, including both m=249 branches and the strict integral power inequalities. It proves the polynomial gap identity and positivity and increasing steps for all m≥269. It also certifies the all-height family polynomial and small rank-sum inequalities. No group-theoretic bounds, logarithmic envelope derivation, or complete Erdős conjecture is formalized here.

Use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. With local output and Mathlib dependencies in LEAN_PATH, run `lean -o Erdos1160OddScalars.olean Erdos1160OddScalars.lean` and `lean Audit.lean`.
