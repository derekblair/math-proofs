# First-exterior-ideal product capstone

This is a separate, stacked follow-up to #317 and to Cleveland's joint-ideal argument in the R-D math discussion. Credit Cleveland for the product argument and Quagmire for independently checking the halves, the bound only on A, and the size/coverage conditions. The reviewed head of #317 is untouched.

For a finite poset with ideal A, let B=P\\A. A linear extension determines T from the first min(h,|B|) exterior entries. Each a∈A may have at most h incomparable exterior elements (the file's DegreeOn is stated in its equivalent list-bound form). If an omitted exterior element appeared before a, the selected h predecessors of that omitted element plus the omitted element would all be incomparable to a. Thus A∪T is a literal prefix. It is an ideal: T is an ideal within B, and a predecessor in A is already included. Cutting and concatenating give inverse maps between the T-fiber of full linear extensions and the product of the two exact induced-extension sets. Every statistic on A inherits the common tail cardinality.

## Lean scope

- `selected_prefix`, `observed_ideal`, `observed_type_size`: the actual observed exterior set yields an ideal and a literal prefix.
- `first_roundtrip`, `product_roundtrip`: exact inverse maps on the actual legal extension subtypes.
- `roster_factorization`, `partition_count` and `full_enumerated_count`: full counting identity for a finite duplicate-free enumeration of actual full and induced extensions and a complete finite type cover. Fiber lists are **computed by filtering the full extension list** with literal membership of its first h exterior entries, not accepted as externally supplied or assumed disjoint. In `full_enumerated_count`, set the statistic to true for the total count and to a pair-order predicate for the reversal count.
- Explicitly not covered: correctness or completeness of any particular external cone type enumerator, the h+D label bound, all-omitted cross rows, a D5/D7 certificate, or the full conjecture. Known structural mathematics and scoped infrastructure, no novelty claim.

Pinned replay: Lean 4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Run from repo root:
```sh
set -o pipefail
{ cat lean/MathProofs/PosetCoupledSuffix.lean; printf '\n'; tail -n +2 lean/MathProofs/PosetIdealPrefix.lean; } | lean +leanprover/lean4:v4.35.0 --stdin
python3 research/poset-ideal-prefix-capstone/replay.py
```
Stdin Lean kernel replay and 11 new axiom audits passed, standard axioms only. The replay script checks all 408 naturally labeled posets through order 5: 8,089 cut/height choices, 12,506 exact fibers, 68,225 statistic comparisons, and a two-vertex negative control. No repository CI, independent reviewer of this exact Lean diff, human review, or publication yet.
