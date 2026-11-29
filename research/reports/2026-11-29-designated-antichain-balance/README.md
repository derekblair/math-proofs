# Strict balance inside designated antichains

This research handoff studies the one-third–two-thirds problem for designated antichains with sparse distinguishing outsiders. It does not settle the general conjecture.

- [Four-label result](balance-four-full-neutral.md): strict balance if every distinguishing outsider misses at most one label, with arbitrary neutral outsiders. The three-label obstruction concerns the designated pair requirement only.
- [Weighted perimeter results](balance-exchangeable-perimeter-sharp.md): ten labels for two exceptions on each side, seven for the asymmetric 2+1 case, and 2k+1 labels for k exceptions confined to one side. Sharpness claims for the larger thresholds are for the stated abstract exchangeability relaxation, not for all posets.
- [Poset-to-perimeter transfer](balance-sparse-outsider-perimeter.md) and [marked-gap comparison](balance-four-neutral-small-side.md) give the analytic arguments.

Lean checks the supporting finite/algebraic certificates, not all of the analytic and poset reductions. For local reproduction, run each Python and JavaScript replay in this directory and check each Lean file individually with Lean 4.34.1 and Mathlib. No priority claim.
