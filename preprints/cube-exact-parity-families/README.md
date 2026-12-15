# Exact edge counts for signed hypercubes and prescribed stars

[Paper (6 pages)](paper.pdf) · [Plain TeX](paper.tex) · [Lean](../../lean/MathProofs/CubeParity/Main.lean) · [Proof map](../../lean/docs/cube-parity.md) · [Verification](../../VERIFY-164.md)

A single signing simultaneously minimizes negative edges among fully frustrated signings and maximizes one colour class when both colours are square-free. Two constructions give exact families near square dimensions, including 51, 63, 67 and 79. The prescribed-star problem fixes all square parities and forbids all-positive squares. In every even total dimension its maximum follows from the frustration index in one lower dimension. Two explicit families cover additional odd total dimensions.

The Lean proof builds the Hamming code, the weighted refinements and the signings of the final cubes. The numerical checks of the smaller weighted cubes in Section 5 are supplementary. The results leave the unrestricted square-free extremal problem open.

## Citation

```bibtex
@misc{mathproofs2026cubeparity,
  author = {{Math Proofs project}},
  title = {Exact edge counts for signed hypercubes and prescribed stars},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/e0c771c0c49bb139c6ff02ad880d270cc0f15bea/preprints/cube-exact-parity-families}},
  note = {Lean proof in MathProofs.CubeParity.Main}
}
```

## Rebuilding the PDF

One pass of plain pdfTeX suffices. The recorded build used pdfTeX 1.40.28 from TeX Live 2025/Debian. Run from this directory with a temporary output directory on the project volume.

```bash
out=$(mktemp -d)
SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 pdftex -no-shell-escape \
  -halt-on-error -interaction=nonstopmode -output-directory="$out" paper.tex
cmp paper.pdf "$out/paper.pdf"
```

The [verification record](../../VERIFY-164.md) gives the hashes of the source and PDF.
