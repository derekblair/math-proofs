# Effective comparison at near-dyadic order 3·2^a

- [Full explicit large-a comparison](erdos1160-near-dyadic-full-explicit-proof.md): the entire count at order 3·2^a is strictly below that at order 2^(a+2) whenever a ≥ 2^(2^101). This is an extremely large effective cutoff for one family in the known eventual comparison of Li–Qiao. It leaves the finite gap.
- [Joint arbitrary-depth moving-defect-two and class-two-core count](erdos1160-defect-two-finite-proof.md): from a ≥ 80, the normal Sylow-three, strongly moving, central elementary Frattini core and defect-two classes fit jointly in the target. The new controls include 210 exact finite rows.
- The accompanying bounded-defect and relative-restriction proofs explain the two structural encodings. They are not end-to-end Lean proofs.

Shared prerequisites on this branch: [normal Sylow-three gap](../erdos1160-normal-c3-all-exponents/README.md), [normal Sylow-three reservoirs](../erdos1160-normal-c3-reservoir/erdos1160-normal-c3-reservoir-proof.md), [split-marker reconstruction](../erdos1160-even-markers/erdos1160-even-markers-proof.md), and [equivariant central towers and strongly moving estimate](../erdos1160-even-moving-core/erdos1160-even-moving-core-proof.md).

Run `sh replay.sh` for the new integer and rational checks; these do not require a group catalogue. The written structural proof and effective extraction of the classical Sims estimate were separately audited.
