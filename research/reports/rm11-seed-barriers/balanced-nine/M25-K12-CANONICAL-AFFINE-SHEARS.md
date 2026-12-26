# Canonical affine layer shear for the rank-six count-twelve join

The centered base takes the same signed value at both layers of each
six-bit quotient point. Every affine layer change
`(x,t) ↦ (x,t+u·x+c)` preserves that base and the conditions being
screened. A full orbit has a lexicographically least sorted support
(and can have sign ties at a centered zero); only smaller supports are
rejected, so sign ties are not discarded.

Doubletons are invariant. Among singleton pairs, scan x in ascending
order. On the first nontrivial changed singleton, its lower-layer
position is the first changed point in the ordered support. It makes
the support smaller precisely when it was on the upper layer. A
layer change that fixes previous singletons and flips x exists if
and only if `(x,1)` is linearly independent of the preceding augmented
singleton vectors. The code computes this condition by a seven-bit
Gaussian basis. It applies the test before the expensive phase and
full Walsh reconstruction in the join.

Independent brute application of all 128 shears to the unfiltered
same-residue output, without using Gaussian elimination, gives exactly
the same rows as the new code.

| Quota, residue | Original pins | Canonical pins | Full palette and phase before → after |
|---|---:|---:|---:|
| q=0, 0 of 128 | 4,855 | 150 | 137,423 → 5,014 |
| q=1, 0 of 128 | 22,445 | 614 | 461,717 → 14,364 |

These are exact same-residue comparisons, not complete quota-one
orbits and not independent proofs of the entire count-twelve chart.
A shear can change the XOR residue. Thus a filtered shard alone
cannot exclude its underlying unfiltered residue; use the canonical
filter across a complete partition (or an unfiltered superset on
any of its shards). The measured 2.119 and 16.824 second controls
are implementation timings, not a complexity claim.

The packed Walsh and XOR implementation (without shear filtering)
also matched all 33,546 q=2 residue-0 pins byte-for-byte, with
23,120,836 full-palette comparisons. No q=2 speed claim is made.

Start from the prior k12 replay setup. Strip the file prefixes, compile
`M25SmallCountShearGates.cpp` and `M25SmallCountExactGates.cpp` as
with the baseline source, and use `bash run-k12-shear-controls.sh 0 1`.
Generate the additional q=2 baseline by using mask 4 in place of mask
`1<<q`, and use `bash run-k12-q2-gate-control.sh` for that comparison.
The attached signed-orbit checker is prepared for the full q=1 census,
not represented as a completed independent census in this update.
