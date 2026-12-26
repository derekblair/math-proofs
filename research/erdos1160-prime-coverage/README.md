# Exact comparison: three odd prime residue classes, plus all large prime cofactors

Let g(n) count isomorphism classes of finite groups of order n. The strict comparison to the next dyadic order, g(q·2^a)<g(2^(a+ceil(log₂ q))), is proved here:

- for every odd prime q and a≥0 with a≤4 ceil(log₂ q) ([uniform high-prime proof](large-prime/proof.md));
- for all a≥0 and primes q≡5 mod 8 ([uniform class proof](five-mod-eight/proof.md)), with the separately completed [cofactor 5](../erdos1160-cofactor5-exact/README.md) providing its split reservoir;
- for all a≥0 and primes q≡3 mod 4 ([earlier class proof](../erdos1160-primes-three-mod-four/README.md)), including the earlier individually completed cofactors [3](../erdos1160-exact-near-dyadic-complete/README.md) and [7](../erdos1160-cofactor7-exact/README.md).

This leaves the moderate prime cofactor region q≡1 mod 8 and a>4 ceil(log₂ q), and non-prime odd cofactors, outside these claims. The uniform exact ranges are separate from [Li–Qiao v3's broader eventual result](https://arxiv.org/html/2610.14509v3). Written proofs and exact computations are not an end-to-end Lean proof.

Run `sh replay.sh` to check all sealed source bytes and regenerate the two packets' finite and analytic receipts. The uniform high-prime control checks 567 exponent/cutoff rows and handles two split-reservoir exceptions using cofactor 5. The q≡5 mod 8 controller checks 29,890 finite moving-mass rows with minimum 60 bits of remaining margin. Each analytic inequality is verified at exact rational endpoints and extended by its written monotonicity argument.
