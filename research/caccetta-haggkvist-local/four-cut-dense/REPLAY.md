# Dense four-separator exclusion

The smallest saturated tilted triangle-case Caccetta–Häggkvist counterexample, if one exists, cannot have a four-vertex separator with two or fewer nonadjacent pairs. Earlier exact certificate checks force exactly two components after removal. See [the signed exact-separator reduction](DenseResult.md) and [the cases with at most one nonedge](UniqueNonedge.md).

This directory is standalone. From this directory, run:

```sh
sha256sum -c SHA256SUMS
python3 verify_dense.py
node independent_dense.mjs
```

The Python and JavaScript certificate checkers build their own finite envelopes and exact constraint matrices. Their rational checks are distinct: the first uses Python's rational numbers; the second scales each leaf to integer arithmetic with a common denominator. Both recover all 15 envelopes and 79 leaves. The proof linking the hypothetical graph to the finite constraints is written, not compiled in Lean here. The sparser four-cut cases and the full conjecture are not resolved.
