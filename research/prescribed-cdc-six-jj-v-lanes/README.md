# J/J common edge with a rich five-support arm: final V cases

At each endpoint of a single common Helly edge the two proper exterior branches support five marks each, their union all six. Call this J/J. The ambient six-mark marked tree is robust (every mark-separating cut has at least four edges). These exact computations treat the no-H part of J/J with at least one old V-only rich arm. They depend on the verified normalized old five-mark profile catalogue (with paired upper cut envelopes), and on the previously established all-depth reasoning that a non-complete profile or a first rich profile of an actual branch is represented unless a solved pure-pair absorption applies. For V-only arms in particular, one can use a first birth because extending any rich child on the same five-support set produces a horizontal line.

The proof uses these three source directories:

- Existing sibling `../prescribed-cdc-six-reciprocal-vv/` in this same PR, not duplicated here: distributed V/V, different omissions, both companions omit the opposite V arm's missing mark.
- `one-cross/`: distributed V/V, different omissions, exactly one such companion omission.
- `one-v/`: precisely one V-only rich arm, for every opposite J shape.

The complete J/J rich conclusion additionally uses the previously checked parts, not reproved here: (i) arbitrary old H-rich arm excluded by the any-horizontal packet; (ii) two old rich arms concentrated at the same endpoint excluded by the rich-projection packet; and (iii) distributed V/V with equal omissions or with different omissions and no cross omissions excluded by the distributed-VV anchor packet (the latter's two companions each contain both missing marks). Combined, these cases exhaust all J/J trees with a rich exterior arm: after excluding H and concentrated richness, at most one V remains per end. With two present and different missing marks, the number of cross omissions is 0, 1, or 2.

The remaining J/J all-thin subcase is **not** covered, nor are longer common subtrees or the whole six-mark theorem. The terminal branch checks are exact C++ enumerations with independent physical/packed-vector controls and Lean-checked algebra lemmas, not an end-to-end Lean proof of the six-mark problem.

Run `./replay.sh <verified five-mark profiles.txt>` with GNU C++20, Python 3, and Lean 4.27. The normalized input SHA-256 is checked before computation. Source-only, no temporary products or generated catalogue are included.
