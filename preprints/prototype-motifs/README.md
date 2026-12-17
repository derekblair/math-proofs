# Exact motif counts near neighborhood prototypes

[Paper (6 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/PrototypeMotifs.lean) · [Proof map](../../lean/docs/prototype-motifs.md) · [Verification](../../VERIFY-173.md)

Fix a simple bipartite pattern and bounds on the number of prototypes, their Hamming radius and the treewidth of the true residual pair graph. On either shore the prototype assignment can be unknown. The graph is given by its original adjacency lists and shore labels. The algorithm counts ordinary or induced unlabeled copies in deterministic soft-linear bit time.

The [research statement](../../research/prototype-residual-fixed-motifs/PROOF.md) motivates the result. The proof here recovers representatives by sorted scans. It uses the width promise to justify repeated degree tests, then eliminates one pattern role at a time by collecting signed weights indexed by a bounded code and one host label. The [Lean theorem](../../lean/MathProofs/PrototypeMotifs/Headline.lean) verifies exact division and the indexed record bound. Section 6 describes the implementation cost of the primitives.

## Citation

```bibtex
@misc{mathproofs2026prototypemotifs,
  author = {{Math Proofs project}},
  title = {Exact motif counts near neighborhood prototypes},
  year = {2026},
  howpublished = {\url{https://github.com/derekblair/math-proofs/tree/978c1702f72163a394aaa9dff570dbce7a496731/preprints/prototype-motifs}},
  note = {Lean proof in MathProofs.PrototypeMotifs}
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
| `paper.tex` | `cab7c3b457c4cfe02a102b1119c3e4dee46c104e3e0399baf9cd058d5aa4ca0a` |
| `paper.pdf` | `7fff3f28a7dd3ba87fddf1331206a9782b67a1b1448bd73b4ff6d0c3b58d4383` |
