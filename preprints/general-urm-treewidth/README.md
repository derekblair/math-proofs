# Uniquely restricted matching in single-log-exponential treewidth time

[Paper](paper.pdf) · [TeX source](paper.tex) · [Proof map](../../lean/docs/general-urm-treewidth.md) · [Verification record](../../VERIFY-197.md)

**PARTIAL.** The paper gives a written algorithm for general graphs,
including signed binary objectives. The [forest report](../../research/reports/2026-11-29-general-urm-treewidth/README.md)
explains the certificate and state reductions. The [counting companion](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explains cancellation, histograms and indexing.

The 126-page PDF gives the terminal comparison on pages 14–17,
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

[Pages 41–44](paper.pdf#page=41) distinguish two kinds of checks.
The [bit controllers](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSetup.lean)
read all records into five tapes in at most $7N+3$ steps. A separate
query restores both endpoint columns and its query words. On the
trial side, the [edge service](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialAction.lean)
reads two slots of a fetched row to classify a proposal.

At the list level [Graph.planned](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlan.lean)
constructs a numbered tree of width $w\le4(t+1)$ from the packet.
Its postorder script evaluates a recurrence with a caller-specified
branch function and payload competition. A $J$-bit key guarantees
that every collected table fits $2^J$ rows. The
[conditional bound](../../lean/docs/general-urm-treewidth.md#what-the-conditional-theorem-requires)
still requires bit implementations of the remaining setup and events.
Proving that these row rules compute the matching histogram is open.

An [independent audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
replays the scripts with name annotations and checks their erasure
against the emitted commands. A [second audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py)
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
