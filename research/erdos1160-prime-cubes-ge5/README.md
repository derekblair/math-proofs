# Exact comparison for prime-cube cofactors q³ with q≥5

For every prime $q\ge5$ and integer $a\ge0$, there are strictly fewer groups of exact order $q^3\cdot2^a$ than of the next dyadic order $2^{a+\lceil\log_2(q^3)\rceil}$, counted up to isomorphism. The uniform argument for $q\ge11$ uses the stronger target $2^{a+11}$. The prime $q=3$ is **excluded**.

[Proof](proof.md). Two distinct unipotent root groups would generate $\mathrm{SL}_2(q)$ and introduce an extra odd prime for $q\ge5$, forcing the full odd Sylow group to be normal in the Fitting quotient. The counting step includes all five odd-group isomorphism types, including the two nonabelian types. It controls their binary tensor and symmetric-square multiplicities and the normalized signature already inside the actual automorphism group. One joint target allocation is used for all types.

| Source family | Exact finite bridge | Minimum outward margin | Analytic cutoff |
| --- | --- | --- | --- |
| $q\ge11$ | 5–383 (379 rows) | 126 bits | 384 |
| $q=5$ | 5–447 (443 rows) | 12 bits | 448 |
| $q=7$ | 3–319 (317 rows) | 36 bits | 320 |

The written proof covers smaller exponents by published group counts or small ordinary dyadic bounds. `bash replay.sh` reproduces the 1,139 finite bridge rows, the exact Fraction tail bounds, and the shared correlated enclosure, which passed a separate cold run. This extends the [odd prime and prime-square program](../erdos1160-all-prime-squares/README.md). It is not verified in Lean, is not the full conjecture, and makes no worldwide priority claim. [Li–Qiao](https://arxiv.org/html/2610.14509v3) gives broader eventual dominance.
