# Sharp dyadic cycle bounds in regular A₅ lifts of K₃,₃ and the cube

[Paper (6 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/A5Lifts.lean) · [Proof map](../../lean/docs/a5-lifts.md) · [Verification](../../VERIFY-154.md)

Every regular $A_5$ voltage lift of $K_{3,3}$ has a simple cycle of length 4, 8 or 16. For the cube the list extends to 32. Both bounds are sharp even for connected lifts. Exactly 960 of the $60^5$ ordered cube tuples in spanning-tree gauge attain 32. They form sixteen free simultaneous $A_5$ conjugation orbits, and all give connected lifts.

The Lean proof covers these statements, including the exceptional set, without any external enumeration hypothesis. The counts by first length 4, 8 and 16 in Section 6 are supplementary numerical results. The [original research files](../../research/erdos-gyarfas/a5-lifts/) preserve the investigation and its sixteen projected walks. The Lean proof uses its own certificates.

## Citation

```bibtex
@misc{mathproofs2026a5lifts,
  author = {{Math Proofs project}},
  title = {Sharp dyadic cycle bounds in regular {$A_5$} lifts of {$K_{3,3}$} and the cube},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/a3624b7b7605263d432e8f66885fa2b51a8463d2/preprints/a5-lifts}},
  note = {Lean proof in MathProofs.A5Lifts}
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
| `paper.tex` | `f7ab6ce0200520850c099c3ddfcb6b9ecd336fad1676a778fe18d055634781db` |
| `paper.pdf` | `c7f5bf2327f58d6e800391f03b861a68279669ca0da982e634f088209335ecd2` |
