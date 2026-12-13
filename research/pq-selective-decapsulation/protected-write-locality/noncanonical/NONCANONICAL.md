# A smaller history-dependent code for the same two-layer schedule

This is an addendum to the protected-write-locality dossier, under its exact fixed synthetic authenticated API and ideal atomic commit/rollback assumptions. It uses no cryptographic primitive or actual stateful service. It deliberately relaxes only *canonicality*: several physical states can decode to the same ideal; all such states preserve exact responses and future admission rules.

## Sharp width 5 at width-3 antichain barriers

With two antichains of width three, the canonical one-bit width is six. The accompanying constant decode table gives a noncanonical five-bit code on exactly the same unit-rank admission schedule. Each row gives a 5-bit integer state and its decoded (phase, subset mask). A listed code accepts an unconsumed operation from its current phase precisely as in the canonical semantic API. For each such request, check its prescribed successor and choose the smallest flipped coordinate among listed one-bit neighbors with the correct decoded target. No lookup result, phase hint, or history log is needed outside those five protected bits. Other requests leave code unchanged. The table checks every listed code, not only sampled paths. The initial code is zero.

The five-bit code is optimal in this noncanonical 2-by-3 model: there are 15 distinct ideals, so at least four bits, and the previously proved one-bit history-dependent obstruction excludes four (there is only one spare code, too few for a duplicated barrier and a duplicated outgoing singleton). A different applicant order may yield different physical codes at the barrier; none changes admission semantics.

## General padding at two layers

For any b>=3, add a disjoint b-3-bit bank A of additional first-layer identities and a disjoint b-3-bit bank B of additional second-layer identities to the same five-bit prototype. The total is exactly 2b-1 bits, one fewer than the canonical single-bit optimum 2b. Encode the semantic current phase as follows:

* If the prototype is in phase 0, use phase 0 with its prototype subset and the independent A bits; B must still be empty.
* If the prototype is at its phase-1 empty barrier but A is incomplete, the full b-wide gate is still in phase 0: all three prototype phase-0 requests are already consumed, with the remaining additional requests determined by A; B must still be empty.
* Once A is full and the prototype has reached phase 1, use phase 1 with its prototype subset and the independent B bits. A thereafter stays full.

A permitted prototype request takes one prescribed physical flip using the decode table. A permitted additional request sets its one previously unset dedicated bit. The phase-0 barrier is reached precisely once both parts of that layer complete, whichever part completed last; nothing besides one of the already described updates changes any protected bit. Requests from the wrong phase or already consumed do not update the code. These cases cover all interleavings. The upper bound does not give the exact noncanonical optimum for b>=4, and it is only for two layers (not a claim that 65 bits suffice for the original 16-by-32 example).

## Reproduction and trust

Run python3 -B noncanonical_seed.py. It validates the direct finite table and compares every physical-state/request pair for b=3..7 to an independent global prerequisite-bitmap semantics, including invalid phase, invalid operation, and duplicates. A deterministic smallest-coordinate selection reaches 26 physical codes covering all 15 ideals, but correctness was also verified for the remaining listed code. The infinite padding family follows from the written case proof. The prototype table was found by bounded integer search; the independent exact verifier, not the search solver, is trusted for the positive claim.

Run pinned Lean 4.27.0 on NoncanonicalSeed.lean. The standard kernel checks all prototype admissions with decide +kernel and proves every_local_lift (only propext/Quot.sound). The Lean declaration expresses the exact local successor property of the finite table; it does not formalize the general padding theorem, resource lower bound, authentication, or transaction assumptions.
