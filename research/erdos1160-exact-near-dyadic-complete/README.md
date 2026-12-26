# The exact 3-times-power-of-two comparison, with no remaining exponents

**Theorem.** Let g(n) be the number of isomorphism classes of groups of order n. For every integer a≥0,

    g(3·2^a) < g(2^(a+2)).

This is the complete exact-order slice of Erdős #1160 in which the smaller order has odd cofactor 3 and the larger order is its next power of two. The [Li–Qiao preprint, v3](https://arxiv.org/html/2610.14509v3) already gives the comparison, and much more, for sufficiently large exponents. This packet fills the remaining finite interval for the specific 3-cofactor family. It does not resolve the original conjecture for arbitrary orders or give a Lean verification.

The same strict inequality holds against any larger power of two: adjoining a direct C2 is an injection on group isotypes. An elementary cancellation argument is enough. In a group with complemented central order-two subgroups A and B, fix retractions to A and B. If one retraction is nontrivial on the other subgroup, both quotients are isomorphic to its kernel. Otherwise the two retractions split off A×B jointly, and the two quotients are again isomorphic. Apply this to the images of the C2 factors in an isomorphism of enlarged groups.

## Proof map

| Exponents | Proof and receipt |
|:--|:--|
| 0–45 | [Sealed finite prefix](../erdos1160-near-dyadic-full-45/README.md), which links the preceding exact rows |
| 46–54 | [Final nine](proof.md), with fresh factor-eight old-four and variable-fibre six receivers, plus exact simultaneous clean reserve arithmetic |
| 55–79 | [Sylow-normalized finite bridge](../erdos1160-exact-finite-bridge-55-79/README.md) |
| 80–383 | [Integer BNV and kernel-first bridge](../erdos1160-exact-finite-bridge-80-383/README.md) |
| 384 and above | [Explicit analytic tail](../erdos1160-explicit-full-tail-384/README.md) |

These intervals partition all nonnegative exponents. The final nine use both 2-Sylow branches, pooled target ranks, and a disjoint split marker. Their minimum verified reserve after the factor-eight sharing rule is 16 log bits, at a=46. The unused cyclic target gives strictness, as in the earlier intervals.

Run `sh replay.sh` for the final nine. It checks the exact source bytes and previously proved receiver dependencies, regenerates both receipts, and compares them byte-for-byte. It does not enumerate the groups, re-prove the structural group lemmas automatically, or certify Lean.
