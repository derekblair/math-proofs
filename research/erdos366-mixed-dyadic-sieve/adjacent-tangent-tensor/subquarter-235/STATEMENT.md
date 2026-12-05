# Expected 0.235 exponent for exact cubefull gap listing

The [weighted recovery and six mixed profiles](../subquarter-238/PROOF.md)
give, with this tighter exact dispatcher, expected
O_epsilon(X^(47/200+epsilon)) bit operations for listing all positive
cubefull pairs at any fixed nonzero signed gap, up to X. This is
the same bit model as the preceding result. No end-to-end
benchmark, Lean proof, priority, positive adjacent pair, or
resolution of the existence problem is claimed.

The uncompressed affine dispatcher uses 78,889 transcript entries
(66,348 positive-margin certificates), 94 cells, and depth six.
The archived proof maps rows to their positively rescaled primitive
integer representatives; the 33,877 distinct positive proof
supports are shared across branches by exact row identity. Small
integer multipliers are used only if exact recomputation confirms
the strict rational margin. A standard-library decoder independently
verifies every distinct margin, then checks that each used support
occurs on the precise branch. Thus no original floating-point
generation outcome, archive checksum or duplicated tree state is
trusted as a proof.

Replay from this directory:

    cat certificate235.part-* > /tmp/certificate235.xz
    python3 certificate.py --read /tmp/certificate235.xz

The decoder does not import optional SciPy in read mode. The exact
fibre caps are in the preceding archive. All archived pieces are
identified in SHA256SUMS.
