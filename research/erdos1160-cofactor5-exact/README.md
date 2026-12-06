# The exact cofactor-five group-count comparison

**Theorem.** For every nonnegative integer a, there are strictly fewer isomorphism classes of groups of order 5·2^a than of order 2^(a+3). This is one exact family within Erdős #1160, not the general conjecture and not a Lean proof. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already gives eventual comparison in substantially broader scope.

## Proof map

- [Small and large branches](outer/proof.md): the published catalogue through a=8 (with the corrected order-1024 count), exact tower bounds for 9–11, exact finite envelope for 53–255, and the uniform analytic tail from 256.
- [Final bridge, 12–52](bridge/proof.md): the normal-Sylow-5 order-two actions inject into the previously proved [cofactor-three comparison](../erdos1160-exact-near-dyadic-complete/README.md) and a separate split-C₂ target reservoir. The remaining actions are counted by the Bockstein: a binary character lifts to a cyclic-four character exactly when its square lies in the inflation kernel. This removes whole classes of impossible finite states. New exact variable-fibre ranks and weighted central Frattini counts then cover the final 41 exponents. The exact comparison at the limiting row a=14 uses less than 0.423791 of the allowed clean supply.

The group-tower and marked-base inputs from earlier [cofactor-seven](../erdos1160-cofactor7-exact/README.md) and [uniform prime](../erdos1160-primes-three-mod-four/README.md) proofs are referenced with exact scope. In odd-prime actions on a self-dual module one must retain the extra fixed cohomology from degree-two classes of the moving kernel; it is already included in this proof.

Run `sh replay.sh` to verify source manifests and regenerate exact finite, analytic and small-mass receipts. The independent rank-two control exhausts all dimension-three polar subspaces of the relevant form in dimensions 4, 5 and 6, giving respectively 30, 620 and 11,160. The check supports the two geometric cases used in the bridge; the general classification and group-theoretic steps are written proofs. No actual enumeration of all groups or end-to-end Lean claim.
