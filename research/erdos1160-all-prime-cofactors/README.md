# Exact comparison for every odd prime cofactor

**Theorem.** Let g(n) count isomorphism classes of finite groups of order n. For every odd prime q and every integer a≥0,

    g(q·2^a) < g(2^(a+ceil(log₂ q))).

The dyadic order on the right is the smallest power of two greater than the source order. The result concerns q·2^a with q prime, not orders with a composite odd part. It is not full Erdős #1160 and has not been verified end-to-end in Lean. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already establishes much broader eventual comparison; this proof treats every exponent in the prime-cofactor family.

## Proof map

| Cases | Complete range and verification |
|:--|:--|
| q = 3 | [All exponents](../erdos1160-exact-near-dyadic-complete/README.md), including the independently replayed last nine cases. |
| q = 5 | [All exponents](../erdos1160-cofactor5-exact/README.md), including the Bockstein, weighted Frattini and low-rank polar bridge 12–52. |
| q = 7 | [All exponents](../erdos1160-cofactor7-exact/README.md), with the [centralizer-exponent correction](../erdos1160-cofactor7-exact/tail/small-c.md) for the analytic middle range. |
| Other q ≡ 3 mod 4 | [Uniform theorem](../erdos1160-primes-three-mod-four/README.md), with the self-dual moving-kernel fixed cohomology term included. |
| Other q ≡ 5 mod 8 | [Uniform theorem](../erdos1160-prime-coverage/five-mod-eight/proof.md), with finite-field semilinear descent and the strict cofactor-five split pool. |
| q ≡ 1 mod 8, a ≤ 20 | [Uniform high-prime theorem](../erdos1160-prime-coverage/large-prime/proof.md) since ceil(log₂ q)≥5. This theorem in fact covers every prime in the range a≤4 ceil(log₂ q). |
| q ≡ 1 mod 8, a ≥ 21 | [Final class proof](proof.md), with an exact finite 21–255 check and analytic tail from 256. It gives the stronger target exponent a+5 with no dependence on q. |

The last class uses arbitrary cyclic 2-primary signatures, not just inversion. In the chart normalization the subgroup is the preimage of the unique 2-Sylow of the automorphism group of the odd cyclic subgroup; restricting this way permits a conjugator that fixes the chosen odd generator. In the earlier signed arguments, “signed subgroup” likewise means this preimage, not the possibly larger full normalizer. Relative fixed cohomology counts and the same-rank receiver are used before comparing the residual populations with the clean reserve.

Run `sh replay.sh` to authenticate this packet and regenerate its two exact receipts. The finite run covers 235 consecutive exponents and 92,269,184 presentation rows; the least remaining integer log margin is 69 bits. For the earlier cases use the wrapper in each linked directory. These controls verify the finite arithmetic and analytic endpoints, not all group-theory arguments mechanically.
