# Exact signed weighted K5 via a projective neighborhood quotient

For input profiles passing a deterministic test, the exact arithmetic bound is
O(n + m^(1.774565 + epsilon)). No decomposition is supplied to the algorithm.
This promise is different from PR #277; the unrestricted problem is unchanged.

- [Quotient construction and baseline proof](PROOF.md)
- [Stronger bound from the triangle budget](TRIANGLE-REFINEMENT.md)

Replay: `sha256sum -c SOURCE.sha256`, then `python3 control.py`. These finite
controls compare staged exact algorithms against literal enumeration. They are
not a Lean proof, a performance benchmark, or a claim of publication priority.
