# GP2: exact strict FF permutation population identity

This repository snapshot contains the substantive Lean proof of a finite signed-grid reduction from the public draft [Exact Permutation p-Values for the Fasano–Franceschini Test Are #P-Hard in Two Dimensions](https://github.com/derekblair/math-proofs/blob/eafcfaba38f1ea510388d6dfbfe6f6fb493d652f/research/ff2-exact-permutation-2026-12-24/paper.tex).

## Statement

For a Boolean cell grid with zero outer boundary and an admissible signed mask, there exists one cloud of distinct x- and y-coordinate ranks, admitting a balanced observation of strict group-summed quadrant score three. The population contains every balanced indexed labeling exactly once. The integer count at or above the observed score, plus the explicitly weighted number of valid grid masks, equals the binomial population count.

The Challenge is self-contained apart from Std. It has one deliberate sorry. The Solution is the machine-checked version, using the full imported proof. This is a finite theorem; no claim that external counting-CSP dichotomy or polynomial drawing preprocessing is proved in Lean. See the cited manuscript's explicit limitations. No historical priority or human peer-review claim.

## Verification

Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), no Mathlib dependency.

```sh
lake build
# Strict source replay without dependencies (Challenge expected warning only)
export LEAN_PATH="$PWD"
lean --trust=0 -j1 -M16384 -t 0 -DwarningAsError=true -o GP2CoreA.olean GP2CoreA.lean
lean --trust=0 -j1 -M16384 -t 0 -DwarningAsError=true -o GP2CoreB.olean GP2CoreB.lean
lean --trust=0 -j1 -M16384 -t 0 -DwarningAsError=true -o Solution.olean Solution.lean
lean --trust=0 -j1 -M16384 -t 0 -o Challenge.olean Challenge.lean
```

The original certificate was independently replayed on a separate machine at Lean 4.34.1. The two split modules and the new wrapper passed strict Lean 4.35.0 replay on the author's Mac. The main wrapper uses only propext, Classical.choice, and Quot.sound. Comparator and independent exact-source replay of the module port are not claimed here until performed.

Original source SHA256 ee5d466fec56d51a58710ba9ce6385d77f77df360b3ac6191322c17f345dae6d. The public module port splits the source and exports declarations; it does not change the original mathematics. The wrapper combines the population properties, score, tail count, and no-duplicate list property.

AI-generated proof and implementation; separate AI review. Human project direction and release approval by Derek Blair; no human mathematical peer review. Exact model identifiers and computation spend unavailable; do not infer historical priority. Apache-2.0 license.
