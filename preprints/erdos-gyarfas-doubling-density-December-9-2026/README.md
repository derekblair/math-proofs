# Minimal Erdős–Gyárfás counterexamples: Lean-checked components and a computer-assisted cubic-vertex bound

[`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) record the results of
pull request #291 at the scope at which they are established. The verification
receipt is [`VERIFY-291.md`](../../VERIFY-291.md) at the repository root.

- **Part I (Lean-verified).** The paper states the Lean theorems of the pull
  request in mathematical notation. For counterexamples of minimum order, they
  give, under stated hypotheses on a two-vertex separator, a two-separator
  dichotomy, apex-degree bounds and nonbipartite small shores (`lean/MathProofs/ErdosGyarfas/ParityIdentification.lean`). Every
  one-edge deletion of a Halin graph, given by the labelled plane-tree
  representation formalized there, keeps a simple C4 or C8
  (`research/erdos-gyarfas-halin-edge-deletion/`). The correspondence with
  the usual notion of Halin graph is standard but not formalized. The remaining theorems are
  the open-fringe classification, exact honeycomb-lattice facts
  (`lean/MathProofs/ErdosGyarfas/Torus*.lean`), and finite and arithmetic
  lemmas. All compile on Lean 4.35.0. Their only axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
- **Part II (computer-assisted, not Lean).** This is the title result: a
  counterexample of minimum order and then minimum size, with n ≥ 54
  vertices, has at least (2n+9)/3 vertices of degree three. It relies on
  Lemmas 3.2 and 3.5 of Ducoffe–Dumitru
  ([arXiv:2609.28594](https://arxiv.org/abs/2609.28594)), the written
  order-quotient argument, and five exhaustive searches in
  [`research/eg-doubling-density/`](../../research/eg-doubling-density/). We
  re-ran all five; their node counts match the committed `VERDICTS.log`.
  **No Lean statement of this bound exists**, and no Lean theorem in Part I
  implies it.

Nothing in the paper proves or refutes the Erdős–Gyárfás conjecture. It makes
no priority claim.

## Build

The PDF was built offline with Tectonic 0.17.0 and its cached bundle. No TeX
installation was used or changed:

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic --only-cached --keep-logs --outdir <dir> paper.tex
```

With that `SOURCE_DATE_EPOCH`, repeated builds are byte-identical. The page
count, fonts and digest are recorded in `VERIFY-291.md`.
