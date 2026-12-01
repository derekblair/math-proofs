# Exact comparison at odd cofactor 27

Let $g(n)$ count isomorphism types of groups of exact order $n$. For every integer $a\ge0$,

$$g(27\cdot2^a)<g(2^{a+5}).$$

This finishes the missing $q=3$ case of the [odd prime-cube result](../erdos1160-prime-cubes-ge5/README.md). It does not settle arbitrary odd cofactors, the cumulative statement, or all of Erdős #1160.

## Proof components

1. [Exceptional quotient classification](affine-classification.md). If the odd Sylow of $G/O_2(G)$ is not normal, there are exactly two possible affine quotients, with linear parts $SL_2(3)$ or $GL_2(3)$. A chosen complement to the 2-core in the preimage of their $E_9$ either centralizes the 2-core or has positive movement divisible by eight.
2. [Normal odd Sylow](../erdos1160-cofactor27-normal/README.md). All five order-27 odd types are included. The published catalogue handles exponents 0–6, exact bridges cover 7–447 and the analytic bound starts at 448.
3. [Exceptional centralizing branch](exceptional-central/proof.md). The $E_9$ is normal in $G$. Its semidirect complement is an order-$3\cdot2^a$ group, with a marked action into the small linear quotient. The exact finite checks cover 7–447 and the analytic bound starts at 448.
4. [Exceptional moving branch](exceptional-moving/proof.md). The first possible exponent is 11. The two cofactor-three and balanced $E_9$ stages share a single grouped receiver, rather than multiplying an unrestricted automorphism count into each 2-group class.

## Common target reserve and strictness

The three populations are a partition. Each exact finite receiver bounds its rankwise marked and clean demands against the same good-form pool at exact exponent $a+5$. At any one target rank each branch has at most $\lfloor a/2\rfloor+2$ demand families, including its clean residual. The normal branch uses reciprocal share $1/(a+4)$ and each exceptional branch uses $1/[2(a+4)]$. Thus their total permitted fraction is at most one: no target supply has been added twice. Target ranks are disjoint. At and above the analytic cutoffs the respective larger share factor $2^{a+3}$ is at least the required finite factors and more than the total number of simultaneous families. The unused cyclic target group gives strictness. The exact catalogue covers the initial exponents.

The structural and numerical arguments are written proofs with exact controls, not group enumeration or an end-to-end Lean verification. [Li–Qiao](https://arxiv.org/html/2610.14509v3) establishes broader eventual dominance, and no worldwide claim of novelty is made here.
