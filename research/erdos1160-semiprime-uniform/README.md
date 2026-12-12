# Distinct odd prime cofactors with product at least 33

For every pair of distinct odd primes p,q with pq≥33 and every integer a≥0, the number of group isomorphism classes at order pq·2^a is strictly smaller than at order 2^(a+6). The uniform shift is independent of the two primes. Direct-factor cancellation supplies any padding up to the next power of two.

The comparison uses all groups in the stated family, not a Sylow-normality assumption. Herzog's theorem isolates odd cofactors 15 and 21 as the only possible nonsolvable cases among distinct odd semiprimes. They are not proved here. The remaining groups have a normal odd Hall subgroup after quotienting by the normal 2-core.

`sh replay.sh` rechecks the exact tiny bounds, the 12- and 305-row finite bridges, and the rational inequalities from exponent 320. The group-theoretic argument is not Lean-verified, and the full Erdős #1160 problem remains open. The [Li–Qiao eventual theorem](https://arxiv.org/abs/2610.14509v3) is broader for sufficiently large orders.
