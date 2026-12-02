# Exact closure of a second blind span-six collar

[The theorem and certificate](PROOF.md) cover gap word `111121115651112` at edge-width 15 in a simple cubic 3-connected graph with a polyhedral projective-plane embedding. All facial contacts with the specified shortest essential cycle are contiguous. The marked face at index 9 (zero-based, span six) may be arbitrarily large; the fourteen other incident faces have size at most eleven.

Run `sha256sum -c SOURCE.sha256`, then `sh REPLAY.sh`. It rechecks all original and imported geometric constraints and performs a separate exhaustive type check of the original, rotated and reflected placements. Add `--score` to replay the bounded type-only screening, which is not part of the theorem. No theorem for all span-six collars or Lean verification is claimed.
