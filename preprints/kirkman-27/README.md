# Orthogonal lines in Kirkman systems of order 27

[Paper (6 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/Kirkman27.lean) · [Proof map](../../lean/docs/kirkman-27.md) · [Verification](../../VERIFY-166.md)

Retain nine of the thirteen classes of a Kirkman resolution. Can their 81 triples be partitioned into nine new classes, each meeting every retained class once?

* For a cyclic Steiner triple system, **no resolution works**. The resolution can break the cyclic symmetry.
* For a resolved system with an order-13 symmetry, **only the affine direction resolution works**. The four omitted directions must form one of the thirteen intrinsic projective lines. Each choice has 648 transversals and its omitted graph is three disjoint copies of the complete graph on nine vertices.

The [cyclic](../../research/tomar-cyclic-sts27-orthogonal-line/README-CYCLIC.md) and [rotational](../../research/tomar-cyclic-sts27-orthogonal-line/rotational-extensions/rotational-order13/README-ROTATIONAL.md) investigations supply the question. The proof checks the reductions and the complete search trees in Lean. It treats a single omitted four-set at a time. Existence of a projective plane of order 12 remains outside its scope.

## Citation

```bibtex
@misc{mathproofs2026kirkman27,
  author = {{Math Proofs project}},
  title = {Orthogonal lines in {Kirkman} systems of order 27},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/6af09d0c85e2d1f77af4b9cbd17a368216bbead8/preprints/kirkman-27}},
  note = {Lean proof in MathProofs.Kirkman27}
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
| `paper.tex` | `9e94b8784e3377b4befff176c4fb8fc7fcdd81727e39d0785cda560a9509172c` |
| `paper.pdf` | `d329f12738e2bf01d3a68dbf69c4a91185e43b88cba425b345ce2d22b3dd3a6d` |
