# Cyclic parent obstruction through 69 and noncyclic abelian order 68

No triangle-free circulant graph of order 53 through 69 contains a 53-vertex
induced subgraph with independence number at most 11. No noncyclic abelian
Cayley graph of order 68 does either, so all abelian groups of order 68 are
excluded as parents. The global Ramsey interval for R(3,12) is unchanged.
Nonabelian parents and orders at least 70 are not covered by this packet.

- [Cyclic proof and replay](cyclic/PROOF.md) verify two independent inventories,
  Fourier and exact integer propagation. At order 69, each of two residual
  masks is exhausted; one also has a direct rational autocorrelation obstruction.
- [Noncyclic abelian proof and replay](abelian/PROOF.md) cover the three exact
  representatives in Z17×Z2² after both raw 96-mask inventories agree.

This extends the [prior cyclic bound through order 68](../ramsey-3-12-cyclic-puncture-53-68/PROOF.md).
For recent prior work on plain circulants see [arXiv:2608.18769](https://arxiv.org/abs/2608.18769).
No priority, end-to-end Lean or full Ramsey result is claimed.

Run each subdirectory's `sh replay.sh`. The two `ROOT-CONTROL.log` files are
fresh standalone replays, and the root `SOURCE.sha256` audits both trees.
