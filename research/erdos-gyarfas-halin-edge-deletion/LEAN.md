# Lean checkpoint: Halin open-fringe grammar

The standalone `HalinOpenFringe.lean` module defines the literal fringe adjacency graph of an ordered finite rooted tree: vertices are address lists, edges join each parent to its child roots and consecutive child leaf paths across their seams. The recursive tree type permits any arity at least two at internal vertices.

- `adjacent_child_cycle` joins two simple boundary paths in adjacent child graphs into a simple cycle of length equal to the path-length sum plus three.
- `openFringe_classify` proves that any such open fringe with no 4- or 8-cycle is a leaf, a cherry, or a double cherry. It uses the actual recursive adjacency relation and explicit length-four and length-eight cycles in the exceptional arities, not just a finite table of allowed pairs.

Replay with Lean 4.34.1:

```sh
sha256sum -c OPEN-FRINGE.sha256
lean --stdin < HalinOpenFringe.lean
```

Lean 4.34.1 accepted the source at the listed hash. This checkpoint does **not** formalize the two slit constructions for edge deletion from a closed Halin graph or the full Erdős–Gyárfás conjecture. The unbounded graph theorem in the analytic proof remains separate.
