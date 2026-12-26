# The sharp order-19 case of Sumner's conjecture

Every tournament on 36 vertices contains every oriented tree on 19 vertices. A regular cyclic tournament on 35 vertices misses the 19-vertex out-star, so the bound is sharp.

The [proof map](host36/HOST36-PROOF.md) combines direct cases, exhaustive tree and signature generation, and exact median/Hall checks. Independent enumerators give 14,044,428,996 signed isomorphism classes up to global reversal. The complete primary run has zero unresolved types, including five terminal cases that are also proved directly.

```sh
sha256sum -c SOURCE.sha256
bash host36/replay-all19.sh /path/to/new-scratch-directory
```

The primary proof uses the [pinned order-18 predecessor](CAPS.md) only for proper-subtree capacities; the order-19 computation itself requires no network. A separate fully regenerated run with alternate normalization is tracked independently. This finite computer-assisted proof is not the general conjecture, a global priority claim, or end-to-end verification in Lean.

For context, [Mat's published finite computation](https://aixiv.online/abs/2611.03526) covers through order 16, and [Kühn–Mycroft–Osthus](https://arxiv.org/abs/1010.4430) prove the statement for sufficiently large orders. No literature-priority assertion about order 19 is made.
