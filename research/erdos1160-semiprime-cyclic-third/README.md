# Nonsoluble cofactors 15 and 21: cyclic third lower central term

This extends the [class-two-core comparison](../erdos1160-semiprime-exceptions/) to all nonsoluble groups whose normal 2-core has either nilpotency class at most two or class three with cyclic third lower central subgroup. The two kernel classes together use strictly less than one quarter of the exact target count, at shifts +4 and +5 respectively, for every source exponent. The quarter is a joint bound, not a separate allocation for each kernel class.

A surjective cyclic commutator-action map and the signed Hall–Witt identity remove a full fibre of choices for each non-spoke commutator. The result neither counts every class-three kernel nor covers classes ≥4. It is not written in Lean.

Run `sh replay.sh` to check 132 exact finite rows, 34 independent partition profiles, literal quotient and Sylow presentations, signed Hall–Witt tests over Z/4, and the analytic tail arithmetic.
