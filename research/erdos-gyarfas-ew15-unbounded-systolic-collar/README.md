# Edge-width 15 does not force short faces along a shortest essential cycle

[The construction](PROOF.md) gives simple cubic 3-connected polyhedral projective-plane graphs with edge-width 15, a unique shortest essential cycle, and arbitrarily large incident faces along that cycle. It blocks an unconditional small-face rerouting step. The constructed graphs contain 8-cycles, so they are not Erdős–Gyárfás counterexamples.

Run `sha256sum -c SOURCE.sha256`, then `sh check.sh` to replay the explicit spherical cover, quotient consistency, all 132 antipodal-distance checks, and two truncation rounds. The infinite statement follows from the written truncation argument. No priority or Lean verification is claimed.
