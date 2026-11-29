# Four excluded size bands for height-six Frankl

For a minimum counterexample to the empty-set-free strict-majority
conjecture among families of inclusion height at most six, minimizing
member count first and universe size second, the four sizes 4n−2,
4n, 4n+2, and 4n+4 are impossible. Its size is therefore at least 4n+6.
This does not solve the height-six case or rule out these sizes for
arbitrary non-minimum families.

- [First two bands](EXCLUDE-FLOOR.md): staircase and actual cross-complement lemma.
- [Third band](EXCLUDE-NEXT.md): trimming the maxima, and exclusion with no
  triple or small-universe theorem required.
- [Fourth band](EXCLUDE-S3.md): paper proof using published Vaughan
  triple and Vučković–Živković 12-element results. Height five and
  Tian minimality are cited in all three proofs.

Independent mathematical review verified the new proofs with these
inputs. No priority claim is made. The new support files verify the
listed local statements, not the complete family theorem. After
pinning Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612,
run each via `lake env lean /absolute/path/to/FILE` from Mathlib:

- `TrimmedFiber.lean`: support containment, invariance of miss counts under
  deleting a fibre maximum, and the weighted equalized table estimate.
- `AtomicBand.lean`: third-band scalar estimates, including a kernel
  cross-check of the small support splits.
- `AtomicFourth.lean`: separate fourth-band large-parameter inequality
  and kernel census for the finite range n = 13 through 19.
- `S3Arithmetic.lean`: fourth-band paper proof's 28 scalar cases directly.
 
Files use no sorry, custom axioms, or native_decide. Geometric and
minimality reductions, plus the published inputs, remain paper steps.
