# Lean checks for the local toroidal closing lemmas

The checked source is `lean/MathProofs/ErdosGyarfas/TorusClosing.lean`,
SHA-256 `7c5e9632d5cc96d3705c4a220badcbb30d97fc557821440a56c4e690f069aaa3`.
An independent Lean 4.35.0 kernel run using `lean --stdin` passed
this exact source; the file was restored byte-for-byte after the run.

- The incidence and positive excess lemmas classify the possible
  genus-one face-length patterns given the stated Euler, cubic and
  facial-length identities.
- The six-wedge sign lemma rules out exactly one equal neighbor at
  every vertex of a cyclic six-term Boolean sequence.
- The decagon lemmas construct explicit C4/C8 witnesses from the two
  stipulated arc patterns and their distinctness, including a conclusion
  in the vertex type excluding both distinguished vertices.

The wedge and cycle results are axiom-free. The incidence and face
classification results use Lean's standard `propext` and `Quot.sound`;
no `sorryAx` was reported. These are abstract closing lemmas, not
an end-to-end formalization of the torus theorem: the graph-to-face
identities, cone metric, holonomy, conformal involution, complete
geometric case split, and exact finite honeycomb replay are still
outside this Lean module.

Reproduce from the `lean` directory:

```sh
lake env lean MathProofs/ErdosGyarfas/TorusClosing.lean
```
