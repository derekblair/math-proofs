# Implementation timing pilot and bit-model note

Benchmarks use the unchanged implementation at [75da4950](https://github.com/derekblair/math-proofs/blob/75da4950e4c832793d6073bdb678176512fdedc4/research/dossiers/succinct-chain-extension-count/chain-count.cjs), whose source SHA-256 is 6e66e0712ebcec5b500036e55465c0ecca1b9e7b852e36fb612a0970d874f81b. The earlier written and separately implemented numerical checks are scoped to that version of the algorithm and do not constitute review of these timing measurements.

## Replay

    node bench.cjs

Node v24.22.3 on one x64 cloud host, December 8, 2026. One process, three warm-up pairs per case, then nine measured pairs alternating algorithm order. Monotonic wall clock; no disk I/O within observations. All computed counts match exactly. The raw observations are in bench.log. These are author microbenchmarks of these two implementations, not a broad speed or hardware claim. Medians in milliseconds:

| n | Outsiders | Intervals | Blocks | Compressed | Explicit |
|---:|---:|---|---:|---:|---:|
| 30 | 8 | identical | 1 | 0.043 | 0.546 |
| 400 | 8 | identical | 1 | 0.049 | 3.653 |
| 10,000 | 8 | identical | 1 | 0.078 | 47.392 |
| 30 | 8 | varied | 12 | 0.295 | 0.109 |
| 400 | 8 | varied | 15 | 0.175 | 1.359 |
| 10,000 | 8 | varied | 15 | 0.260 | 39.558 |
| 30 | 12 | varied | 12 | 3.580 | 1.283 |
| 400 | 12 | varied | 23 | 6.469 | 15.997 |
| 4,000 | 12 | varied | 23 | 6.903 | 156.357 |

Explicit wins on the two short varied cases; block compression wins on the other seven chosen fixtures. No claim is made about an optimized alternative baseline, any production workload, or run-to-run generality. Driver SHA-256 1dba454e383d44ac3662637d1978e090194785c7cc744424458f0662d138538b; raw log SHA-256 0c9ca03c83a35a69f8a784ffda4a4c1e422b3fe4da78adae9d41b9f5e596ee7a.

## Arithmetic versus bit complexity

For count bit length B=O(r log(n+r+1)), the stated O(r³2^r) arithmetic operations imply a conservative O(r³2^r B²) bit bound with schoolbook arithmetic, plus endpoint sorting and input/order setup. Big-integer vector storage is O(2^r B) bits, plus input and temporary mask/index storage bounded by the same order for r≥1. At fixed r this is polynomial in the binary length of n; the output itself can grow with log n. This bound is not an elapsed-time model.
