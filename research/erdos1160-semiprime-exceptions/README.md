# Odd semiprime exceptions 15 and 21: explicit partial counts

For the two cofactors left out of the [uniform semiprime proof](../erdos1160-semiprime-uniform/), these packets bound all soluble groups and those nonsoluble groups whose normal 2-core has nilpotency class at most two.

- The [soluble proof](soluble/proof.md) covers all exponents. Beyond the fully tabulated initial cases its allocation uses less than half of every target-rank census, with target shifts +4 for cofactor 15 and +5 for cofactor 21.
- The [nonsoluble class-two proof](nonsoluble-class2/proof.md) bounds that whole slice by less than one quarter of the entire target census. It allows arbitrary exponent and abelianization in the class-two kernel.

These bounds combine directly without disjoint target pools. The unresolved cases are nonsoluble groups whose normal 2-core has nilpotency class three or greater; the full comparison at each cofactor outside the stated small orders is not asserted. These are written group-theoretic proofs and exact numerical replays, not Lean verification.

Run `sh replay.sh` with Node.js and Python 3. The runs reproduce the two families' finite and rational comparisons, the 126 class-two finite rows and the four literal simple or almost-simple quotient checks.
