# Direct finite mass check and assembly for Agrawal IV.1

The finite-sparse verifier can now use a function for the mass bounds.
For (L\ge128) and (0<k<L) it uses the smaller of (k) and (L-k)
in a Stirling bound. It computes a directed rational enclosure with an
integer square root, without building the log-factorial array used by the
previous verifier. Lean checks the mass inequality, its use in the grouped
row, and the adjoining-slab reduction with numerical guard assumptions.
Eight sample intensity intervals of the slab (1460\le n\le1581) now pass
the kernel with the direct mass calculation. This is a sample, not the
entire finite certificate.

Lean also checks `BinomialAngularKL.agrawal_IV1_assemble`, a conditional
assembly theorem whose premises are the previously separated cases plus
the missing finite-sparse branch. It proves the reflection reduction
(p\mapsto1-p), includes the two endpoints, and uses the (x=1/4) anchor in
the small-tilt branch. The replay fixture takes its moment, endpoints and
reflection definitions from the pinned angular development. The
assembly does not assume any statement marked as an axiom.

    bash VerifyIV1Assembly.sh lean -j1 --stdin

Exact replay: Lean 4.34.1, mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`; input SHA-256
`a4c2326e8a9f7d01bce2a92fbcdc768062a359e2f9e993ef40f06701253d8e28`.
Both results use only the usual axioms. A full finite-sparse kernel
certificate and the unconditional terminal theorem are still pending.
