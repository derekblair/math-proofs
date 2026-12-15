# Prior work and implication checks

**14 December 2026 PST · NO_MATCH_FOUND_WITHIN_DOCUMENTED_SCOPE.**
The target was an external example, family or theorem that already gives
$\omega'_2>B_k(2k-2)$ in a $C_{2k}$-free graph of maximum degree
$2k-2$, for even one $k\ge3$. I also looked for the exact eight-cycle
profile and the positive large-degree ranges. The comparison below is a
written literature assessment. A search cannot establish priority.

## What the sources say

* **Original scope.** [Cames van Batenburg, Kang and Pirot, v1, p. 3](https://arxiv.org/pdf/1903.06087v1#page=3)
  state Conjecture 7 without a printed lower cutoff in the conjecture
  sentence. The following conditional sharpness example starts at
  $\Delta=2k-2$. It supplies exactly $B_k(\Delta)$, including the bare
  clique at that endpoint. Theorem 8(ii) has the weaker $10k^2(\Delta-1)$
  bound. Part (iii) also forbids $2k+1,2k+2$ and gives
  $(2k-1)(\Delta-1)+2$, compatible with the new witness.
  The even-cycle branch of [Cames van Batenburg's thesis, Conjecture 4.1.8](https://woutercvb.github.io/PhDThesisWcamesvanbatenburg.pdf#page=65)
  uses the index $2k-1$ in our notation and already includes the endpoint.
* **The survey really includes six.** [Cranston, v4 of 29 May 2026,
  Conjecture 29, pp. 20–21](https://arxiv.org/pdf/2210.05915v4#page=20)
  has $\Delta\ge\max\{4,2k-2\}$ and excludes all copies of the cycle.
  The formula predicts 21 at $k=4,\Delta=6$. The page also distinguishes
  the bipartite result. The $k=2$ case with $\Delta\ge4$ is unaffected.
* **A particularly close precursor.** Conjecture 9 on the same
  [original page](https://arxiv.org/pdf/1903.06087v1#page=3) takes
  $K_{k-1,\Delta}$ with $\Delta-k+1$ leaves on **one** large-side vertex.
  Its $k\Delta-k+1$ edges give exactly $B_k(2k-2)$ at the boundary.
  To get the present graph remove one of those leaves, join the hub to
  a second large-side vertex and put $k-2$ new leaves there. This keeps
  the degree cap, gains $k-2$ and introduces triangles. The new link
  connects pendants across hubs and the parity check keeps the forbidden
  even cycle out. The one-hub example alone does not yield a violation.
* **Cho, Choi, Kim and Park.** [Preprint v1, Conjecture 5](https://arxiv.org/pdf/2003.10139v1#page=3)
  prints $\Delta\ge1$ and the equivalent expression
  $(2k-1)\Delta-\binom{2k-1}{2}$. The [journal abstract](https://onlinelibrary.wiley.com/doi/10.1002/jgt.22700)
  explicitly uses $\max\{4,2k-2\}$. Both include the disputed degree.
  [Theorem 1.5](https://arxiv.org/pdf/2003.10139v1#page=4) gives
  $(2k-1)\Delta+(2k-1)^2$, leaving an additive gap
  $(2k-1)(3k-2)$ above the proposed bound. Theorems 1.3–1.4 have
  extra restrictions. The chord creates a triangle and also a five-cycle
  through two distinct small-side vertices and a third large-side vertex.
  Neither restricted theorem applies. The matching statement is their
  [Lemma 4.3](https://arxiv.org/pdf/2003.10139v1#page=11). The contribution
  in #188 is a repaired argument and formalization of that result.
  Only the arXiv proof was compared.
* **The classical cycle obstruction.** With the notation of
  [Füredi, Kostochka, Luo and Verstraëte, pp. 1253–1254](https://users.renyi.hu/~furedi/PUBS3/furedi_238_kostochka_ruthluo_verstraete_Erdos-Gallai-stability_II.pdf#page=2),
  start with the Kopylov graph $H_{3k-3,2k,k-1}$. It joins an
  $(k-1)$-clique to $2k-4$ independent vertices and a disjoint edge.
  The universal clique vertices have degree $3k-4$, too high. Erase
  their internal edges to get the leafless core, then add the private
  leaves. The circumference mechanism is classical. The original graph
  does not meet the degree requirement.
* **A different extremal problem.** [Lu, Qiao, Ying and Song, v1,
  Theorem 1.3](https://arxiv.org/pdf/2611.38638v1#page=3) bound the
  strong clique number of a finite loopless multigraph by
  $\Delta^2+\lfloor\Delta/2\rfloor^2$. This implies the numerical
  upper bounds for the first four caps 0–3. At cap six it gives 45.
  Their cited balanced five-cycle blow-up with parts of size $k-1$
  has degree $2k-2$ but contains a $2k$-cycle. Use part sequence
  $0,1,2,3,2,1$, append $k-3$ repetitions of $2,1$, then close at
  the initial vertex. Use fresh vertices on each visit before closure.
  Parts 1 and 2 each supply exactly $k-1$. Thus that equality example
  cannot supply the boundary violation. The general bound also does
  not deliver the linear tail as $d$ grows.

**What survives.** The candidates for a contribution are the
degree-preserving modification and boundary refutation, the full
eight-cycle profile (especially the upper bounds at 4–6 and the exact
tail), the six-cycle result from five and the general sharp upper
ranges with their support theorem. Attribute all ingredients above.
Do not count two discoveries for #171 and #185. No earlier external
source located here supplied the counterexample, so the redirect
condition did not fire. A direct precedent would remove the refutation
from any novelty claim while leaving independent upper bounds to be
assessed on their own.

## Dated query log

All queries below were run for this packet. Counts are observations on
the date above, include this repository and can change. I used the
[arXiv API](https://export.arxiv.org/api/query) with `sortBy=submittedDate`,
`sortOrder=descending`, `max_results=100` and screened all returned titles.

| `search_query` | Hits |
|---|---:|
| `ti:"strong clique" OR ti:"strong cliques"` | 7 |
| `(abs:"strong clique" OR abs:"strong cliques") AND (abs:cycle OR abs:cycles OR abs:forbidden)` | 3 |
| `(ti:"strong chromatic index" OR ti:"strong edge coloring" OR ti:"strong edge colouring") AND (abs:cycles OR abs:cycle OR abs:forbidden)` | 6 |
| `abs:"2K2-free" AND (abs:circumference OR abs:"maximum degree" OR abs:"long cycles")` | 1 |

The four requested PDFs were separately retrieved and checked. In
particular the title searches miss [Lu et al.](https://arxiv.org/abs/2611.38638).
[The July 2026 strong clique index paper](https://arxiv.org/abs/2607.02698)
concerns the unrestricted bound and degree–diameter questions.
The literature search also used “strong clique number edge colouring
cycles C2k free graph forbidding even cycles blowup strong clique index
matching Cames van Batenburg Pirot” and “counterexamples forbidden even
cycles maximum strong clique C6 C8”.

[OpenAlex](https://api.openalex.org/works?filter=cites:W2921972394%7CW3012632971%7CW3169953137&per_page=100&select=title,doi,publication_year)
returned 10 records in the combined cited-by query. Semantic Scholar
`/graph/v1/paper/{id}/citations?fields=title,year,externalIds&limit=100`
gave 9 for `DOI:10.1016/j.indag.2019.09.003`, 2 for
`DOI:10.1002/jgt.22700` and 0 for `ARXIV:2003.10139`.
`ARXIV:1903.06087` returned HTTP 429. The corresponding DOI query
succeeded. These are overlapping title screens. No claim of complete
citation coverage or full-text review of every citation is intended.

**GitHub.** Global REST searches, including bare IDs as written, via
`gh api -X GET "search/$kind" -f "q=$q" -f per_page=100`. I retried
rate-limited and incomplete calls and used the completed results.

| Query | Code | Issues incl. PRs | Commits | Repositories |
|---|---:|---:|---:|---:|
| `1903.06087` | 42 | 0 | 0 | 0 |
| `2210.05915` | 18 | 0 | 0 | 0 |
| `2003.10139` | 45 | 1 | 54 | 0 |
| `2611.38638` | 7 | 1 | 1 | 0 |
| `"strong clique" "C2k"` | 55 | 3 | 7 | 0 |
| `"strong cliques and forbidden cycles"` | 25 | 0 | 0 | 0 |
| `"C8-free" "strong clique"` | 15 | 9 | 12 | 0 |
| `"C6-free" "strong clique"` | 18 | 10 | 14 | 0 |

The bare IDs include unrelated numerical matches. I screened repository,
path and title metadata and opened plausible external hits including
[the high-girth literature note](https://github.com/congyuemao/strong-edge-colouring-research/blob/4d698dd690a08f66895692ac70495bac59fbdd71/research/high_girth_clique_literature.md)
and [Erdős 149](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/problems/extremal_graph_theory/E0149/_index.md).
These concerned girth, four-cycles or general edge colouring. An
additional repository PR title search included non-default branches.

**Web.** Representative literal searches, alongside each bare ID with
strong-clique or forbidden-cycle terms, and the two paper titles with
`correction`, `erratum` or `corrigendum`, were

- `"strong clique" "C2k-free" conjecture counterexample hairy clique (Kang OR Pirot) graph`
- `"strong cliques" C6-free C8-free exact graph theorem 5Δ 7Δ`
- `"strong clique" "Conjecture 29" Cranston 2k hairy clique counterexample`
- `"2K2-free" circumference maximum degree maximum edges long cycles extremal graphs kopylov graph strong chromatic index`
- `"neighbourly sets" "even cycles" C6 C8 graphs extremal size forbidden cycles`
- `"antimatching" "C6-free" maximum graphs C2k strong cliques distance matching`
- `"neighborly sets" graphs circumference even cycles Kopylov graphs without cycles`
- `"strong clique" "C2k" conjecture site:github.com 2026`
- `site:arxiv.org "strong clique" "forbidden cycles" C2k-free 2025 2026`

Search results included the source papers, thesis, survey, work on
the unrestricted problem and vertex cliques under another definition.
Index coverage, unindexed work, alternative terminology, non-default
branches, journal-only revisions and inaccessible full texts remain
limitations. No MathSciNet or zbMATH systematic review is claimed.
