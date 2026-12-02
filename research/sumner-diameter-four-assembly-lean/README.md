# Original-label case assembly

The proof threads the actual midpoint, signed-wing equivalence, and original vertex order into the sharp host copies for stars, pure cores and fully crossed cores. In the genuinely mixed case with an aligned leaf, the embedding step is taken as an explicit premise, with both directions present in the actual core. This is not an unconditional diameter-four embedding.

The final glue theorem can discharge the premise with an original-label adapter for the mixed-aligned construction, after its own verified CI.

The accompanying original-label adapter discharges the mixed hypothesis by
ranking positive crossing demands before zero crossing demands on each actual
arm sign, preserving every dependent leaf index. The resulting statement
`oriented_tree_diameter_four_sharp_host` is the intended full sharp
diameter-four theorem. It is draft source pending pinned kernel CI; no
verification or general Sumner conclusion is asserted. The geometry control
checks small maximum-forward orders independently and does not substitute
for the theorem.

```sh
lake build Mathproofs.Combinatorics.TournamentDiameterFourMixedOriginalLabels
python3 research/sumner-diameter-four-assembly-lean/mixed-quota-control.py
```
