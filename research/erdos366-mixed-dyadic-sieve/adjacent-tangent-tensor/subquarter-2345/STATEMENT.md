# Expected 0.2345 exponent for exact cubefull gap listing

The [six weighted mixed profiles](../subquarter-238/PROOF.md)
yield, with this tighter independently replayed dispatcher, expected
O_epsilon(X^(469/2000+epsilon)) bit operations to list all positive
cubefull pairs up to X at any fixed nonzero signed gap. The model
is the same as the 0.235 result. No end-to-end benchmark, Lean proof
of this bound, positive adjacent pair, or conjecture resolution is
claimed.

There are 98,356 transcript entries including 84,592 strict
positive-margin certificates, 102 cells, depth seven, 973 primitive
rows, and 34,833 distinct shared supports. The verifier recomputes
every rational margin and every support inclusion; archive checksums
are provenance, not proof. The support compression is described
in the [previous release](../subquarter-235/STATEMENT.md).

    cat certificate2345.part-* > /tmp/certificate2345.xz
    python3 certificate.py --read /tmp/certificate2345.xz

The verifier uses only the Python standard library.
