# Dyadic cycles in projective cubic maps with at most nine unmarked vertices

[Paper (6 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/ProjectiveNine.lean) · [Proof map](../../lean/docs/projective-nine.md) · [Verification](../../VERIFY-169.md)

Let a finite connected simple cubic graph have a polyhedral cellular embedding in the real projective plane. If at most nine vertices lie on no triangular face, the graph has a **simple cycle of length 4, 8 or 16**. The total order can be arbitrarily large. The last section illustrates why 16 is needed.

The [research dossier](../../research/erdos-gyarfas-projective-nine-unmarked-complete/README.md) supplies the question. Following the [facial-triangle contraction](../../research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md), the proof tests four families of simple boundaries in the contracted map. A single tree of integer inequalities covers all counts from zero through nine unmarked vertices. The Lean theorem `ProjectiveNine.projective_nine` takes the original graph and its facial walks. The example in the last section is supplementary.

## Citation

```bibtex
@misc{mathproofs2026projectivenine,
  author = {{Math Proofs project}},
  title = {Dyadic cycles in projective cubic maps with at most nine unmarked vertices},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/5638e1f15ce720c91a34d82f494dd8a205d54a6b/preprints/projective-nine}},
  note = {Lean proof in MathProofs.ProjectiveNine}
}
```

## Rebuilding the PDF

Only `paper.tex` is required. Two passes of pdfLaTeX resolve the references. The checked environment used pdfTeX 1.40.25 (TeX Live 2023/Debian) in `alexgshaw/overfull-hbox:20251031` with image digest `sha256:67fe0ccc0ff2305d6fcb3652977d377b901bb7bd96904b6765835935574992e1`. The timestamp, fonts, packages and working directory can affect PDF bytes.

The following Bash commands use the existing local image, with no network, from this folder. Set `WORK` to a scratch directory on the project volume.

```bash
set -euo pipefail
exec 9>/tmp/dominic-lean-build.lock
flock 9
df -h / .
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
build=$(mktemp -d "$WORK/paper.XXXXXX")
cp paper.tex "$build/"
docker run --pull=never --rm --network=none --cap-drop=ALL \
  -v "$(realpath "$build"):/work" -w /work -e SOURCE_DATE_EPOCH=1797120000 \
  alexgshaw/overfull-hbox:20251031 sh -ec '
    for pass in 1 2; do
      pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex >pass$pass.txt
    done'
cmp paper.pdf "$build/paper.pdf"
pdfinfo "$build/paper.pdf"
sha256sum paper.tex "$build/paper.pdf"
flock -u 9
```

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `6f11a65fa77fade33b482354b2bc688d8bcf923016009b5615b446cdcb4a14c2` |
| `paper.pdf` | `670fc7cd7069c828d398b272975720e9ead468f4361ed5cf779b43dc565de26f` |
