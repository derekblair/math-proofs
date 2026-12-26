# Exact comparison for odd cofactor forty-nine

For every integer $a\ge0$, there are strictly fewer group isomorphism types of exact order $49\cdot2^a$ than of exact order $2^{a+6}$, the next power of two.

[Proof](proof.md): the cyclic and elementary odd Sylow subgroups of the Fitting quotient are counted jointly in every moving stratum and share one nonsplit target allocation. The elementary signature group is the field semilinear $C_{16}\rtimes C_2$ with 28 subgroups. Moving dimension three has a substantially sharper marker because an individual nontrivial binary irreducible of dimension three is not self-dual and its fixed multiplier vanishes.

The published Besche–Eick–O’Brien catalogue covers exponents 0–5; the exact bridge covers 6–255, with 250 rows, 92,269,184 base-bound precomputation rows and minimum outward margin two bits; the analytic bounds cover 256 onward. The exact controls and Fraction mesh were independently cold-replayed. Run `bash replay.sh`. Earlier exact treatments of [nine](../../erdos1160-cofactor9-exact/README.md) and [twenty-five](../../erdos1160-cofactor25-exact/README.md) supply named receiver and presentation bounds instead of reheaping the same target pool.

This proves the all-exponent comparison for one composite family. It is not an end-to-end Lean proof, a global priority claim, a cumulative comparison, or a solution of the unrestricted conjecture. [Li–Qiao](https://arxiv.org/html/2610.14509v3) already proves broader eventual dominance.
