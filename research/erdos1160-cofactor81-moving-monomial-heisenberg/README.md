# Cofactor 81: joint moving monomial and Heisenberg branches

This counts two exceptional families of groups of order 81·2^a whose quotient by O₂(G) does not have a normal Sylow 3-subgroup. The normal odd core F acts nontrivially on O₂(G), and F is either elementary abelian with a monomial quotient image on its three-dimensional module, or the exponent-three Heisenberg group. The two families share one rankwise reserve at target order 2^(a+7).

The key structural step identifies the odd-core normalizer with an exact fiber product, recovering its nonsplit odd lifts without charging an unconstrained extension. Balanced moving types and a nested cofactor-three chart control the count. Run `sh replay.sh` for the finite image checks, the 376 integer comparison rows (minimum 10 outward bits), and the rational inequalities from exponent 384.

Elementary block-image cases and centralizing odd cores are outside this packet. This is neither the full cofactor-81 comparison nor an end-to-end Lean proof.
