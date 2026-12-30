# Uniquely restricted matching in single-log-exponential treewidth time

[Paper](paper.pdf) · [TeX source](paper.tex) · [Proof map](../../lean/docs/general-urm-treewidth.md) · [Verification record](../../VERIFY-197.md)

**PARTIAL.** The paper gives a written algorithm for general graphs,
including signed binary objectives. The [forest report](../../research/reports/2026-11-29-general-urm-treewidth/README.md)
explains the certificate and state reductions. The [counting companion](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explains cancellation, histograms and indexing.

The numbered recurrence keeps a present optimum even when its signed
mass vanishes. Pages 29–30 give the [three-file transfer bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFiles.lean).
Pages 30–32 describe a second evaluation. Its [Lean theorem](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderAdvice.lean)
bounds annotated gates, transfers and peak bits through the final
probe. The library is shared by all trees, masks and weights at the
specified dimensions. The proof includes space for that library and
all commands.

The compiled result agrees with all accepting numbered histories.
Uniform construction of the library, command tape and wiring remains
outside the bound. Full solver bit-time, global peak storage from the
graph input and the comparison with graph counts remain outside
this verified scope.

## Rebuild

With Tectonic and a populated cache, run the following from the
repository root. Use a private output directory for the log and PDF.

```sh
paper=preprints/general-urm-treewidth
out=$(mktemp -d)
tectonic -C --keep-logs --outdir "$out" "$paper/paper.tex"
pdfinfo "$out/paper.pdf"
qpdf --check "$out/paper.pdf"
```

The [verification record](../../VERIFY-197.md) distinguishes the
checked declarations from the remaining drafts. The long historical
receipts describe older revisions, including superseded failures.
