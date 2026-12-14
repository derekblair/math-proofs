# Dyadic cycles in projective cubic maps with at most nine unmarked vertices

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/ProjectiveNine.lean) · [Proof map](../../lean/docs/projective-nine.md) · [Verification](../../VERIFY-169.md)

Let a finite connected simple cubic graph have a polyhedral cellular embedding in the real projective plane. If at most nine vertices lie on no triangular face, the graph has a **simple cycle of length 4, 8 or 16**. The total order can be arbitrarily large. The last section illustrates why 16 is needed.

The [research dossier](../../research/erdos-gyarfas-projective-nine-unmarked-complete/README.md) supplies the question. Following the [facial-triangle contraction](../../research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md), the proof tests four families of simple boundaries in the contracted map. A single tree of integer inequalities covers all counts from zero through nine unmarked vertices. The Lean theorem `ProjectiveNine.projective_nine` takes the original graph and its facial walks. The example in the last section is supplementary.

## Citation

```bibtex
@misc{mathproofs2026projectivenine,
  author = {{Math Proofs project}},
  title = {Dyadic cycles in projective cubic maps with at most nine unmarked vertices},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/master/preprints/projective-nine}},
  note = {Lean proof in MathProofs.ProjectiveNine}
}
```
