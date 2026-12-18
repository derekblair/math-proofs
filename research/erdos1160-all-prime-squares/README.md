# Exact domination for every odd prime-square cofactor

Let $g(n)$ count isomorphism types of groups of exact order $n$. For every odd prime $q$ and integer $a\ge0$,

$$
g(q^2\cdot2^a)<g(2^{a+\lceil\log_2(q^2)\rceil}).
$$

The right side is the smallest dyadic order larger than $q^2\cdot2^a$. For **every $q\ge11$** the uniform proof in fact gives the stronger bound with target $2^{a+7}$.

## Proof map

| Odd prime | Exact proof |
| --- | --- |
| 3 | [Cofactor nine](../erdos1160-cofactor9-exact/README.md) |
| 5 | [Cofactor twenty-five](../erdos1160-cofactor25-exact/README.md) |
| 7 | [Cofactor forty-nine](cofactor49/README.md) |
| All $q\ge11$ | [Uniform proof](proof.md) |

The uniform proof compresses normalized Sylow-2 actions in the cyclic and elementary odd quotient types, giving an order-independent signature count instead of a per-generator cost growing with the prime. A single target allocation pays for the two types jointly. The uniform finite bridge checks all exponents 4–319 with minimum outward margin nine bits; ordinary small counts cover 0–3; rational bounds and a finite enclosure cover the analytic tail from 320. The separate 49 bridge covers 6–255 with minimum outward margin two bits. The same-order comparison for [every odd prime cofactor](../erdos1160-all-prime-cofactors/README.md) is separate.

Run `bash replay.sh` here for the 49 and uniform replays. The nine and twenty-five sections have their own scripts and source manifests. Independent exact cold replay reproduced all finite comparison rows and all rational tail controls.

[Li–Qiao's eventual dominance theorem](https://arxiv.org/html/2610.14509v3) is broader asymptotically. The contribution here is an exact all-exponent result for **every odd prime or odd prime-square cofactor**, not worldwide priority, a cumulative count, an arbitrary composite-cofactor theorem, a resolution of the unrestricted Erdős conjecture, or an end-to-end Lean proof.
