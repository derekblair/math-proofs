# Fifteen is the minimum order of a split B–G counterexample with domination number three

Computer-assisted result. Ordinary independent review and Lean verification are pending; no priority or all-chordal minimum claim.

## Question and theorem

The Barcalkin–German property of a graph G means that a spanning supergraph H has the same domination number as G and a vertex clique cover of that size. This is the property in [Aharoni–Szabó, Problem 1.6](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf), not the Cartesian-product Vizing inequality.

**Theorem.** Every split graph of order at most 14 and domination number three has this property. There exists a 15-vertex split graph of domination number three without it.

## Lower bound: reduce to three finite families

Fix a split partition into an independent set L and a clique C. The cases with at most five leaves are handled analytically below, so the pair-support reduction need only be used with at least six leaves. If two leaves have no common center neighbor, their closed neighborhoods are disjoint cliques. Complete the remaining vertices to a third clique. A dominating set meeting the remainder needs at least one other vertex from each of the two neighborhoods. A set avoiding the remainder sees no new adjacencies. This proves the property in that case.

Thus suppose all leaf pairs share a neighbor. The leaf neighbor sets S_i⊆C are nonempty and pairwise intersecting. Each S_i by itself dominates the whole graph, so |S_i|≥3. Write F_i=C minus S_i. No F_i has size greater than |C|−3. Every pair of centers lies in some F_i, or it would dominate G. Also F_i∪F_j≠C by common-neighbor support. Therefore |C|≤4 is impossible; if |C|=5, each of the ten center pairs needs a different row F_i of size two and the graph has order at least 15. (The case of an empty independent set is a clique and cannot have domination number three.)

For |L|≤5, the positive cases at order below 15 follow from the explicit proof in [the five-leaf dossier](https://github.com/derekblair/math-proofs/pull/352). For |L|=6 and order below 15, there are at most eight centers, covered by [the written six-leaf theorem](https://github.com/derekblair/math-proofs/blob/70720dc21d810a7d10c026fa2c6f0c0f2035a5f9/research/dossiers/bg-six-leaf-completion/README.md). What remains is exactly (|C|,|L|)=(6,7),(6,8),(7,7).

## Saturation and exact certificates

With full pair support, any dominating set of size one or two can be converted to a center-only set of size at most two: replace a selected leaf by any neighboring center, whose closed neighborhood includes that of the leaf. Since |C|≥6 in the census, lack of a dominating pair is equivalent to every center pair lying in some F_i. Add cross edges until this condition becomes inclusion-maximal. This preserves the domination number exactly three: it cannot increase, and the pair condition prevents decrease. If the enlarged graph has a spanning three-clique supergraph of domination number three, so does the original graph.

In a saturated graph, deleting any x from any nonempty F_i would destroy pair coverage. This is equivalent to x lying in a pair contained in F_i and no other row. Thus singleton rows and nonempty duplicate rows are impossible. Empty rows are allowed with multiplicity (they correspond to leaves adjacent to all centers); they are padded back to the exact |L| before checking completions.

The exact checker enumerates nonempty row sets. Choose an uncovered center pair, considering only compatible rows (never allow two rows whose union is C). For each eligible row covering that pair, recurse with it selected and temporarily forbid every earlier eligible row for this branch. Every valid extension has a unique first selected eligible row. A complete cover cannot be extended to another saturated profile, because any added row would have no private pair. Check the private-pair condition explicitly at each complete cover. The pruning by the maximum number of pairs per remaining row is only an upper bound on attainable coverage and cannot delete a feasible extension.

For each leaf count, sort row sets and quotient by every permutation of C, counting all labeled profiles; this is graph isomorphism by center relabeling and reordering the leaves. Only an explicit witnessed completion can pass. The program searches three leaf cells and center allocations, allowing empty cells; it outputs a three-cell partition of the full vertex set, adds only edges within its cells, and verifies each of the full graph's unordered vertex pairs by direct closed-neighborhood union. Since the original graph has a dominating triple, the resulting graph has domination number exactly three. Its clique cover has at most three parts and cannot have fewer.

| Centers | Leaves | Labeled saturated profiles | Orbits | Verified completions |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 7 | 240 | 3 | 3 |
| 6 | 8 | 600 | 4 | 4 |
| 7 | 7 | 30,270 | 19 | 19 |
| | | **31,110** | **26** | **26** |

Replay with `node check.cjs > /tmp/bg-split-min.log && diff -u check.log /tmp/bg-split-min.log`. The log contains the representatives, orbit sizes and explicit partition masks. Low bits mark leaves (in sorted row order with trailing empty rows), high bits mark centers. All arithmetic is exact integer bitmask arithmetic.

## Attainment and limitations

The 15-vertex split witness in [the original counterexample dossier](https://github.com/derekblair/math-proofs/pull/313) has five independent leaves and one of ten clique centers for each leaf pair. Two centers cannot dominate all five leaves, and replacing a leaf by a neighboring center cannot weaken domination, so the domination number is three. The noncompletion proof for this exact graph is in #313; no changes to it or the smaller analytic dossiers.

Cleveland identified the small-center exclusion and saturation reduction; Brian supplied the case assembly, exact enumerator and certificates. The December 8 search used the original paper and exact named-property/split/minimum queries. The original paper also gives a 15-vertex line graph of K6 as a different non-B–G example; it is not the split-scope minimum theorem above. The full 2012 related B–G Cartesian-product paper and earlier cited literature were not exhaustively audited. Lean, a separate numerical replay and a priority determination for this result remain outstanding.
