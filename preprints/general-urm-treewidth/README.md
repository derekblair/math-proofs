# Uniquely restricted matching in single-log-exponential treewidth time

[Paper](paper.pdf) · [TeX source](paper.tex) · [Proof map](../../lean/docs/general-urm-treewidth.md) · [Verification record](../../VERIFY-197.md)

**PARTIAL.** The paper gives a written algorithm for general graphs,
including signed binary objectives. The [forest report](../../research/reports/2026-11-29-general-urm-treewidth/README.md)
explains the certificate and state reductions. The [counting companion](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explains cancellation, histograms and indexing.

The 125-page PDF gives the terminal comparison on pages 14–17,
the optimum and labelled histogram proof on pages 26–28, and
the postorder resource estimates on pages 29–33. Pages 33–35
give the graph input format, path construction and additional costs.
Pages 35–37 give the treewidth proof, exhaustive search bound and
slot operations for trees with joins. [Pages 38–41](paper.pdf#page=38)
give a direct bit algorithm from graph records through the reply.

The [checked drivers](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderHistogram.lean)
accept either a source with a valid nice decomposition or a graph
file with one record per edge. Both require correct mask and signed
weight fields, sufficient score width and graph edges for all
requirements. An absent answer means infeasibility. Otherwise the
score is attained and maximal over uniquely restricted matchings
obeying both masks. Each integer coefficient counts those optima
of a given size. At least one is positive.

Two drivers start from graph records alone. The [path version](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCarry.lean)
uses the file order. The [treewidth version](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTreewidth.lean)
finds a minimum-width tree by exhaustive search. The proof relates
the result to [ordinary bag decompositions](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBags.lean)
including isolated vertices. The search visits factorially many
candidates in the edge count. Slot sweeps have instruction and
storage bounds through joins. The [simultaneous storage bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRetained.lean)
for selected data is independent of the number of candidates.
Fully padded libraries are impractical to materialize even at one slot.

The direct algorithm uses [separators](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md)
to obtain width at most $4(t+1)$ and inserts rows in reverse trial
order. The paper bounds both bit-time and total peak storage by
$2^{O((t+1)\log(t+2))}N^{O(1)}$ for $N$ graph bits. The full bit bound
remains a **written proof**.

[Pages 41–43](paper.pdf#page=41) describe the new machine checks.
[Build.grouping](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGrouping.lean)
constructs a trimmed shape from the records alone at width at most
$4(t+1)$. It bounds all terminal assignments including failed guesses.
The [trial proofs](../../lean/docs/general-urm-treewidth.md#direct-bit-algorithm-from-graph-input)
cover framing, clock order, address decoding, operand reads and a
conditional job bound. Graph setup at bit cost, conversion to the
earlier solver and the local row-processing routines remain open.
An [independent replay](../../research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py)
uses the Lean shapes in Python signed tables and compares the resulting
histograms with direct enumeration.

## Rebuild

With Tectonic and a populated cache, run the following from the
repository root. Use a private output directory for the log and PDF.

```sh
paper=preprints/general-urm-treewidth
out=$(mktemp -d)
cp "$paper/paper.tex" "$out/"
printf '<fontconfig/>\n' > "$out/fonts.conf"
(cd "$out" && SOURCE_DATE_EPOCH=1798632000 FONTCONFIG_FILE="$out/fonts.conf" \
  tectonic --only-cached --untrusted --keep-logs paper.tex)
pdfinfo "$out/paper.pdf"
pdftotext -layout "$out/paper.pdf" "$out/paper.txt"
```

The [verification record](../../VERIFY-197.md) distinguishes the
checked declarations from the remaining drafts. The long historical
receipts describe older revisions, including superseded failures.
