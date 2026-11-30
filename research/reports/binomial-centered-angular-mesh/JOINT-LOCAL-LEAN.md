# Local rational bounds for the high-tilt joint guard

Lean verifies both directed bounds on the exact endpoint contribution
p^(T²)+(1−p)^(T²). The sextic bound uses the same two angular coordinates
as the kernel. Concavity gives the alternative bound for T²≤1, and
monotonicity of real powers gives the other side. An explicit sufficient
Taylor sum for exp(z) makes each upper bound a rational reciprocal.
The log 2 lower bound comes from Mathlib.

Lean also verifies that the degree-12 polynomial and eighth-order even
Taylor approximation produce the rational local bound used by the
external guard. The coefficients are exact integrals of powers of the
minorant. They are computed by integer polynomial multiplication and
rational summation, with a theorem identifying them with the real
integrals. The upper bound applies over an entire interval [l,r] for u,
using l in the exponent and r in the prefactor.

    bash VerifyJointLocal.sh endpoint /path/to/math-proofs lean -j1 --stdin
    bash VerifyJointLocal.sh kernel lean -j1 --stdin

Stitched SHA-256: endpoint
`3a90d872edcc3f081b72c6bb6be539064e37abf83ba99033fd10dea75225d29c`;
kernel
`c3cb00433e91d576f85254b275b104867b7a19487bb2fe1b5cce394bbfc1c353`.
Pinned Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
exited zero with only standard axioms for the new bounds.

This is local soundness, not a Lean replay of the 1,129 rectangles or
unbounded tails. The remaining assembly must check the rational
pi/square-root/mesh enclosures, finite cover and tail cases. The sparse
middle grids are separate and also not fully Lean-checked.
