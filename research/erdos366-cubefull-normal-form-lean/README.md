# Canonical 3-full decomposition

For positive n, every prime dividing n divides it to exponent at least three if and only if there exists exactly one positive triple (a,b,c) with n=a^3 b^4 c^5, b and c squarefree and coprime. No coprimality with a is required. In particular, n=1 is included, n=0 is excluded. The proof gives the exact prime-valuation formulas via residues modulo three.

This verifies the normal form used in the enumeration, not the search implementation, the 10^24 search claim, or Erdős Problem #366.

Pinned Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to this package directory followed by the installed Mathlib dependency build directories, then run `lean -o CubefullNormalForm.olean CubefullNormalForm.lean` and independently `lean Audit.lean`.
