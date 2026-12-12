# Erdős #1160 for every prime odd cofactor congruent to 3 mod 4

Let g(n) be the number of isomorphism classes of finite groups of order n. For every prime q congruent to 3 modulo 4 and every a≥0, the count at order q·2^a is strictly less than the count at its next power of two, 2^(a+ceil(log₂ q)). More strongly, for every such prime q>7 and every a≥0,

    g(q·2^a) < g(2^(a+4)).

These comparisons are uniform even for q≫2^a. They do not cover the other prime congruence class, composite cofactors, or full Erdős #1160. The group-theoretic proof and exact replay are not Lean verification. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) prove a much broader sufficiently-large comparison; the claim here is the exact all-exponent range and stated uniform four-bit bound.

## Proof map

- q=3: the [complete cofactor-3 comparison](../erdos1160-exact-near-dyadic-complete/README.md).
- q=7: the [complete cofactor-7 comparison](../erdos1160-cofactor7-exact/README.md), with the [middle BNV allowance](../erdos1160-cofactor7-exact/tail/small-c.md) valid down to integer centralizer exponent 194.
- q≡7 mod 8, q>7: the [uniform odd-order action argument](odd-order-of-two/proof.md); every nontrivial irreducible comes in a dual pair. The source's a+5 comparison is a stepping stone to the sharper shared comparison below.
- All q>7, q≡3 mod 4: the [uniform four-bit theorem](proof.md), including q≡3 mod 8 where the irreducibles are self-dual and a finite-field descent count bounds each semilinear dihedral involution. The cofactor-3 injection supplies a strictly underfilled split-C₂ target pool; the other good-form targets have no split C₂.

Pinned references to the original cofactor-7 enclosure use its pre-clarification source SHA. The linked current proof removes its misstated centralizer threshold and supplies an exact bound at the actual threshold c≥194; it does not change the low mesh or final numerical margins.

Run `sh replay.sh` to verify the source SHA manifests and cold-run the middle correction, both finite controllers and the exact rational transfer. The final finite controller covers every integer moving mass m=10,…,a in a=10,…,255: 30,381 (a,m) rows, no prime loop, at least 20 bits of remaining counting margin. Group-theoretic lemmas have written arguments rather than executable checks.
