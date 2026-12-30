# Uniquely restricted matching in single-log-exponential treewidth time

[Paper](paper.pdf) · [TeX source](paper.tex) · [Proof map](../../lean/docs/general-urm-treewidth.md) · [Verification record](../../VERIFY-197.md)

**PARTIAL.** The paper gives a written algorithm for general graphs,
including signed binary objectives. The [forest report](../../research/reports/2026-11-29-general-urm-treewidth/README.md)
explains the certificate and state reductions. The [counting companion](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explains cancellation, histograms and indexing.

The numbered recurrence keeps a present optimum even if its signed
mass vanishes. The postorder section on pages 29–30 treats a separate
evaluation of that recurrence. The Lean build through
[scheduled_files](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFiles.lean)
checks the transfer cost and simultaneous space for three files
holding completed tables, raw rows and the current collection.
The full bit-time and global peak storage remain open in Lean.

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
