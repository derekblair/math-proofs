# Three more exact exclusions and a mixed biquadratic control

Both eight-residue chart 77 partitions and the chart 78 k11
partition completed with zero survivors.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests |
| --- | --- | --- | --- | --- |
| 77 | 70 | 10 | 45,759,835,779 | 209,421 |
| 77 | 70 | 12 | 7,571,421,750 | 104,343 |
| 78 | 97 | 11 | 279,611,114,212 | 0 |

All 24 provenance, block, and independent quota audits passed, with
313,764 physical calls from 261,464 emitted pins. Independent block
audits also passed for chart 21 k10 residues 12 through 14; that chart
remains partial. Replay each table entry with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.
The ledger has 114 of 167 exact external exclusions. These are not Lean
certificates or a solution to the full conjecture.

## Mixed biquadratic test

If A and T are the transforms of the chart f of weight w and a
k-point signed correction c, expand their squares into constant and
unordered-pair terms. Orthogonality gives

```text
sum_y (A(y)^2 - w) T(y)^2
 = 512 * sum_{a<b} c(a)c(b) sum_{u<v: u XOR v = a XOR b} f(u)f(v).
```

Both unordered-pair factors contribute 2, and the equal difference
character contributes 128. Enforcing the resulting congruence modulo
512 with exact Parseval rejects none of the 167 cases. This relaxation
is not used for pruning. All 256 seeded direct checks passed.
