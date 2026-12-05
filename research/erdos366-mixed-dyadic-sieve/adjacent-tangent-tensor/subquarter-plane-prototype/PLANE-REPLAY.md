# Exact finite plane-curve recovery with constructive p-adic auxiliaries

Run `python plane.py` with Python and SymPy. This prototype implements
the small plane-curve entry point of the affine enumeration lemma:
choose a group of primes whose product exceeds the integer gradient
bound, enumerate smooth residues from the equation itself, lift via
the implicit p-adic expansion, use HNF plus exact rational LLL to
extract a polynomial, and recover common integral roots by
resultants. Singular points are solved separately. The literal
scan runs independently after the search and is never needed to
seed residue classes.

The five small cubic fixtures returned exactly 15 integral points,
including one singularity. The search generated 408 smooth residue
charts at three primes before exact entire-output comparison.
The fixed small degree and prime scale satisfy the exact
Gram–Schmidt test on these fixtures; the reference raises an error
rather than guessing if that test fails. Solving the general choice
of degrees and scales is part of the mathematical proof, not a
production implementation here. This does not implement birational
projection of every space curve or the outer cubefull dispatcher,
does not give a timing or a stronger checked cutoff, and is not Lean.
