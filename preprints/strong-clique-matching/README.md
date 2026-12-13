# Matchings in strong cliques and even cycles

[Paper (7 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/StrongCliqueMatching.lean) · [Proof map](../../lean/docs/strong-clique-matching.md) · [Verification](../../VERIFY-153.md)

A corrected proof of [Cho–Choi–Kim–Park, Lemma 4.3](https://arxiv.org/pdf/2003.10139v1#page=11). For $k\ge3$, an ordinary matching of $2k$ edges inside a strong clique forces a simple cycle of length $2k$. The sharp matching bound in a graph without that cycle is $2k-1$. An eight-vertex graph shows why $k=2$ is excluded.

The paper gives the path and cycle constructions, including the three-edge remainder for $k=3$, and illustrates the choice problem in the original argument. See the [corrected draft](../../research/dossiers/strong-clique-cckp-lemma43-corrected/proof/CORRECTED_PROOF_v2.md) and [earlier Lean development](../../research/dossiers/strong-clique-cckp-lemma43-lean/) for the history. The separate large-degree outline in the dossier is outside this result.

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
| `paper.tex` | `4ff54fa45d32c62ac5462372e9c38c32adb9655a9a7fe66eaf6bd0529d1e13da` |
| `paper.pdf` | `79e600f94ea25a6847d5ea6e1f0c26bfafc1ab735894e4953df26a1a95d264f9` |
