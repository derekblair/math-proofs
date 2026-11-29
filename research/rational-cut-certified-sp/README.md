# Exact low-cut-rank factors and series-parallel homomorphism kernels

For raw ordered adjacency lists with maximum dyadic sibling rational cut rank r, the zero-error randomized factor pipeline takes expected soft-O(m min(r,max(1,Δ)) + n r^(ω−1)) bit time. Randomness affects running time only. The earlier soft-O(mr+n r^ω) pipeline was deterministic. Fixed weighted two-terminal series-parallel pattern kernels use a rank-width exponent derived from their expression, with an additional scalar root-parallel saving. One genuinely 2-connected example is a fixed necklace of double-path bundles, with exponent 2(ω−1).

See [PROOF.md](PROOF.md) for the input model, exact bit bound, decomposition theorem, historical references, and limitations. These are homomorphism counts; injective copies and unrestricted fastest bounds are not claimed.

Run `python3 verify.py` and compare with [VERIFY.log](VERIFY.log). The 429 exact semantic controls cover Gram layout, a field-isotropy adversary, coarsened nonsymmetric products, weighted cactus, Hadamard and Frobenius contractions, and literal non-cactus necklace counts. The Python is a small scalar oracle, not a performance implementation or Lean proof.
