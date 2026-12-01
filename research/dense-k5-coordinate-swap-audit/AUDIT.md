# Dense exact weighted K5: primary scope, and a failed coordinate-swap lift

## What the sources establish

* [Vassilevska Williams and Zamir, arXiv:2611.09764v1, §6](https://arxiv.org/html/2611.09764v1#S6) report a prior AI-discovered improvement in **finding** five-cliques over the ω(2,1,2) baseline, without an explicit K5 exponent, algorithm, proof or weighted K5 theorem. They describe this prior result as leading to the different, simplified §4 decomposition. Their explicit weighted proof in §3 is for nine-role patterns, with a two-disjoint-wedge case; general clique transfer is for sufficiently large fixed k. Therefore no weighted K5 claim follows from the public text of §6, and any future matching detection route would need attribution rather than a priority claim. The unavailable details also mean we cannot assert that any new weighted method represents their exact originally found algorithm.
* [Jabal Ameli, Mohrin, and Nederlof, arXiv:2611.24750v1, Theorem 1 and §2–3](https://arxiv.org/html/2611.24750v1) give exact unweighted K6 in O(n^5.97) time and O(log n) bits of work space, for read-only random-access adjacency. Their proof uses signed correction factors for a pair of string equalities, comparing factored and direct evaluation. Section 4 explicitly leaves truly sub-enumeration polylog-space K5 open. This is about the n^5 bound under space restrictions, not the dense weighted n^4 boundary in unrestricted polynomial space.
* Matrices below use the all-field curve W from [Amanov–van den Berg–Zuiddam, arXiv:2610.30054v1, Theorem 1.2](https://arxiv.org/html/2610.30054v1). Standard 2+2+1 K5 weights produce an n²×n² pair-compatibility matrix, so an algorithm that explicitly builds it cannot break n^4 simply by a better inner-axis rank exponent. The delayed assembly addressed below is one attempted workaround, not a lower bound for dense K5.

## Exact coordinate-swap lift over arbitrary signed weights

Make disjoint tagged role domains, each padded to n=q^t for fixed integer q≥2. For pivot pairs (a,c) and (b,d), introduce fresh copies (a',c') and (b',d'). Put the weighted K4(a,b,c,d) factor and a–e,b–e on the left, and c'–e,d'–e on the right. The original K5 polynomial is the sum of that product with equality indicators (a,c)=(a',c'), (b,d)=(b',d'). All original ten factors occur exactly once in the product. Nothing requires positive weights.

For each coordinate pair of symbols write equality as P+(I−P), P the swap; this is the decomposition from the K6 source. Expand along both pivot pairs. In one term independently fix swap sets S1,S2, and write s_i=|S_i|, k_i=t−s_i. For the first pair, fix only the left *oriented* symbols (a_i,c_i) on the k_1 correction coordinates. They must differ. On the s_1 swap coordinates (a_i,c_i) are free and c'_i=a_i. On each correction coordinate the right may use either the same orientation (coefficient +1) or the reversed one (−1). Consequently right c' is in a product domain of size 2^(k_1) with signed factors ±1 according to its orientation. It depends on left a's free prefix on the s_1 swap coordinates and on the fixed left oriented context, but **not** on left c's free swap coordinates. This remains true when each tag-pair edge function is independent and asymmetric across tags.

For a first-pair context u and free a, form
`X[u,a;e] = w_ae(a,e) Σ_c' sign(u,c') w_ce(c',e)`.
The sign/summation is exactly the allowed right c' orientation set, with a unique compatible a' per c'. Likewise form Y[v,b;e] for the second pair. The e weight can be folded into one factor or into the e summation uniformly. Precompute the matrix
`Q[u,a;v,b] = Σ_e X[u,a;e]Y[v,b;e]`.
For any fixed two contexts, Q is simply a pair factor on the remaining free a,b labels. Multiply into the original a–b edge weight. The remaining exact term is weighted K4 over the free original four labels, two with q^(s_1) choices and two with q^(s_2). This is a valid finite-ring identity, even when some exact terms vanish after cancellation. Controls compare the original five-label polynomial against this transform directly.

The composite 1st axis has q^(s_1)·[q(q−1)]^(k_1) states, and analogously for the second. Assembly of X,Y uses at most n times axis size times 2^(k_i) signed terms. For a fixed mask pair, dense Q can be computed in W(x,y,1)+ε, where x,y are normalized log_n axis sizes. The weight tables need only O(log n)-bit modular arithmetic for polynomially bounded integer weights.

## What fails in term-by-term summation

Even granting that the apex matrices could be built for free, a fresh application of dense 3-group K4 to each context does not certify a global <n^4 algorithm when independently summing mask pairs. Consider only balanced mask pairs s_1=s_2=pt. Their K4 part costs at most n^(25p/8+ε) per context for each of `[q(q−1)]^(2(1−p)t)` contexts. The resulting worst-class exponent charge, with the binomial count of masks, is

    E(p)=4−(7/8)p+2(1−p)log_q(1−1/q)+2H_2(p)/log_2(q).

Here 0≤p≤1, and rounding p t changes only subpolynomial factors. This is an **upper-bound charge for the selected implementation**, not an intrinsic lower bound on any of the counters. Its true analytic maximum is

    4+2 log_q((1−1/q)+q^(−7/16)) > 4

for every q≥2, by the entropy conjugate identity. Thus it is not enough that each *given* balanced mask term has a sub-n^4 upper bound. Summing the masks with these charges loses even before analyzing unbalanced masks or the apex products. One needs joint mask computation, orientation reuse across contexts inside the remaining K4, or a fundamentally different evaluation. This route has not reconstructed the unspecified §6 speedup and provides no new dense K5 runtime bound.
