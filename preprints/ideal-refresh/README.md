# Adaptive and static bounds for ideal rotating shares

[Paper (5 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/IdealRefresh.lean) · [Proof map](../../lean/docs/ideal-refresh.md) · [Verification](../../VERIFY-160.md)

The model has four two-bit views. Each reports one Boolean answer. An adaptive plan guesses the entire two-bit target with optimal probability $5/8$. A plan whose functions are fixed in advance achieves at most $1/2$ and can attain it. For $r$ independent copies the optima are $(5/8)^r$ and $(1/2)^r$, even when queries interleave and a joint decoder guesses the whole vector. A query is restricted to one view of one copy.

The paper proves the bounds directly and gives both chronological plans. `IdealRefresh.headline` formalizes the full result from the seven original fair bits. The [original investigation](../../research/reports/2026-11-29-ideal-adaptive-refresh/README.md) also links to notes on other models. Those results are outside this theorem.

## Citation

```bibtex
@misc{mathproofs2026idealrefresh,
  author = {{Math Proofs project}},
  title = {Adaptive and static bounds for ideal rotating shares},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/29bb773d0b0bae0b7d3a7604eea920134a3ba502/preprints/ideal-refresh}},
  note = {Lean proof in MathProofs.IdealRefresh}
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
| `paper.tex` | `8e436c33ab1b2f45f827b24857482d510b1e8a849901727c46a7f33b0045947a` |
| `paper.pdf` | `604ec27e039157853ecd7ed79e201d538e51abd99ffc659ee0b9d92f6c793d4f` |
