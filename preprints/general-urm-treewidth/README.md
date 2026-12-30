# Uniquely restricted matching in single-log-exponential treewidth time

[Paper](paper.pdf) · [TeX source](paper.tex) · [Proof map](../../lean/docs/general-urm-treewidth.md) · [Verification record](../../VERIFY-197.md)

**PARTIAL.** The paper gives a written algorithm for general graphs,
including signed binary objectives. The [forest report](../../research/reports/2026-11-29-general-urm-treewidth/README.md)
explains the certificate and state reductions. The [counting companion](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explains cancellation, histograms and indexing.

The 115-page PDF gives the [three-file transfer bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFiles.lean)
on pages 29–30. Pages 30–32 cover the [compiled evaluator](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderAdvice.lean)
and its shared library. Pages 32–33 explain how to construct and
run the program from bits.

The [source generator](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGenerate.lean)
takes a valid nice decomposition and graph data with bounded weights.
It writes one record per edge. The [solver](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderUniform.lean)
reads the decomposition and records, constructs the library and
command tape, runs the serialized program and writes a reply.
The reply gives the optimum and every signed coefficient over all
surviving numbered histories. A zero polynomial can accompany a
present optimum.

The bound counts search trials, plan visits, annotated gates,
transfers and selected peak storage. It leaves the bit cost of a trial and
temporary storage during construction open.
Obtaining the decomposition, proving full solver bit-time and global
peak storage from the graph, and identifying the result with graph
counts remain open in this Lean development.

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
