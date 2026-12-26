# Chart 76 exact exclusion and a mixed-cubic control

For chart 76 (Walsh weight 73), all eight residues at 11 corrections
completed, with 13,819,657,340 nominal ordered pairs, 57 mean calls,
and zero survivors. All eight provenance and block audits passed;
independently derived quota counts matched the 57 calls from 33
reported pins. The ledger contains 111 of 167 external exact exclusions
in this branch. These are not Lean certificates.

Replay: `bash run-sharded-durable.sh 76 11 73 8 m31-right-three-planes`.
Chart 21 orbit-mask residues 9 through 11 also passed their separate
audits. That chart is not yet excluded.

## Mixed degree-three Walsh moment

Let A and T be the Walsh transforms of a chart f and a distinct
k-point signed correction c, respectively. In the expansion of T^3,
triples with equal indices contribute (3k-2)T: either all indices
agree or one of three pairs agrees. Each unordered triple of
distinct points occurs six times. Walsh orthogonality then gives

```text
sum_y A(y) [T(y)^3 - (3k-2) T(y)]
 = 128 * 6 * sum_{a<b<d} c(a)c(b)c(d) f(a XOR b XOR d).
```

This supplies a congruence modulo 768. A bitset dynamic program imposes
the congruence and exact Parseval simultaneously. All 167 input
chart/count pairs still pass this relaxation. It gives no new
exclusions and is not used in the search. A separate direct expansion
matched the identity on 256 seeded controls.
