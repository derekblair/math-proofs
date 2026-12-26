# Exact comparison for odd cofactor twenty-five

For every integer $a\ge0$, the number of isomorphism types of groups of exact order $25\cdot 2^a$ is strictly below that of exact order $2^{a+5}$, the next dyadic order.

[Proof](proof.md): classify the cyclic and elementary Sylow 5-subgroups of the Fitting quotient and count the two populations jointly in every moving mass. The joint mark uses the diagonal wreath Sylow group in $\mathrm{GL}_2(5)$, its actual 34 signature subgroups, fixed-head Jordan and centralizer bounds, and a separate exact treatment of moving dimension four. Unlike the [cofactor-nine proof](../erdos1160-cofactor9-exact/README.md), this argument does not need a separate split target pool. It shares one nonsplit reserve without double counting.

The published Besche–Eick–O’Brien catalogue covers exponents 0–6; the exact variable-fibre bridge covers 7–19; the exact conservative bridge covers 20–383; the analytic tail covers 384 onward. A cold replay reproduced both bridges, including 462,409,664 base-bound precomputation rows for the larger bridge, and the two rational tail checks. The two bridges leave minimum outward margins of 16 and 10 bits. Run `bash replay.sh` to reproduce the source-checked computations.

[Li–Qiao](https://arxiv.org/html/2610.14509v3) already gives broader eventual dominance. This is an exact all-exponent result for one composite cofactor, not an arbitrary-composite comparison, a cumulative count, a worldwide priority claim, or an end-to-end Lean proof.
