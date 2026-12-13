# Live novelty re-verification — 2026-12-02

Checked on bakkie on 2026-12-02, starting 19:30 UTC (11:30 PST). **A prior public refutation of the unrestricted weighted-sum extension WAS FOUND.** The brief's desk-check conclusion does not survive this check. This does not invalidate any witness, but the preprint/PR must not claim the first obstruction, or the first obstruction at `(13,7)`.

## Prior primary records

1. Cinna Davis / `1337isnot1337`, [An obstruction to a common interlacer for Jacobi–Stirling descent polynomials](https://github.com/1337isnot1337/solved-conjectures/blob/ef5b1e420b3a880a9e0c4bf107d4ac269e707c1f/research/gessel-lin-zeng-common-interlacer/obstruction.md), commit `ef5b1e420b3a880a9e0c4bf107d4ac269e707c1f`, author timestamp **2026-11-24T08:25:33Z**; [public issue announcement](https://github.com/1337isnot1337/solved-conjectures/issues/84#issuecomment-7126120075), **2026-11-24T08:25:35Z**. The note uses `A_(14,{1,…,8}) + 150 A_(14,{7,…,14})` and an exact negative Laguerre form at `x=-5`. This explicitly rules out extending the MW26a arbitrary-nonnegative-weight assertion to every deletion level.
2. The same repository's [A structural obstruction to the common-interlacing approach to Gessel–Lin–Zeng](https://github.com/1337isnot1337/solved-conjectures/blob/6a7a4f5eef3b1d16d071fca6a3e363b246bd6520/research/gessel-lin-zeng-descent-roots/COMMON-INTERLACING-BARRIER.md), original commit `6a7a4f5eef3b1d16d071fca6a3e363b246bd6520`, **2026-11-24T14:29:05Z**; [announcement](https://github.com/1337isnot1337/solved-conjectures/issues/84#issuecomment-7134752588), **2026-11-24T14:40:09Z**. Section 3 already gives `A_(13,{1,…,7}) + 234 A_(13,{7,…,13})`, degree 18, 16 simple negative roots, and one nonreal conjugate pair. The ORIGINAL commit was retrieved and inspected, not just the current branch. The current file has a later Markdown-only rewrite. Its claims also include rootwise monotonicity under earlier deletion and asymptotic failure for at least six deletions and four retained bars. **No minimality claim** is made there. Neither inspected note contains the `(31,4)` or `(28,25)` witnesses, and their asymptotic range does not cover either boundary. This is a bounded source comparison, not proof of exclusive priority for those endpoints.

Both public standard-library checkers were downloaded, inspected, and replayed successfully locally; logs are `research/prior-laguerre-replay.log` and `research/prior-k13-replay.log`. These checks confirm the finite certificates, not the entire structural/asymptotic argument. Local snapshots and commit metadata are under `research/`.

A separate [Tang–Ding repository](https://github.com/Tang1206cc/glz-conjecture-proof), v1.2.0 dated 30 November 2026, claims a complete computer-assisted proof of the **uniform-sum** GLZ conjecture, [DOI 10.5281/zenodo.24660096](https://doi.org/10.5281/zenodo.24660096). Its README was retrieved (`research/glz-repo-readme.md`). This claim was not audited or built in this task. It concerns a different assertion; do not report the uniform conjecture as unconditionally still open on the strength of the catalogue alone.

## Search scope and limitations

Live general-web queries included:

- `"2610.03111" counterexample OR refutation OR sharpness`
- `"Jacobi-Stirling" "nonnegative" "counterexample"`
- `"Jacobi-Stirling descent" "2026" real-rooted`
- `"Jacobi-Stirling" "weighted" "counterexample"`
- `"Jacobi-Stirling" "Corollary 2" sharpness`
- `site:github.com "Jacobi-Stirling" "refutation"`
- `site:arxiv.org "Jacobi-Stirling" "descent" after:2026-10-02`
- `"Jacobi-Stirling" "924"`, `"Jacobi-Stirling" "800" "28"`, `"Jacobi-Stirling" "155" "13"`, and `"Jacobi-Stirling" "common interlacer" counterexample`.

General-web search surfaced MW26a, SymCat, and an unrelated Zhu Hankel-positivity counterexample. It did NOT surface the matching prior weighted obstruction. Authenticated GitHub issue search did. The exact commands were `gh search code '"2610.03111"'`, `gh search code '"JacobiStirling" "counterexample"'`, `gh search code 'JacobiStirling'`, and `gh search issues '"Jacobi-Stirling" "descent"'`, each with `--limit 100` and structured JSON output. The first two returned no hits despite the subsequently verified source: zero search hits are not evidence of absence. Results are saved in `research/github-*-search.json`.

Direct Google HTTP searches were attempted with normal search and `gbv=1&udm=14`; HTTP 200 returned a JavaScript/redirect shell, not readable results. Their HTML and extracted text are saved. The available web search tool was used as fallback; it does not identify its engine as Google. Firecrawl was installed but unauthenticated; no login or install was attempted. **Live web was reachable** through direct HTTP, the web tool, and GitHub; Google-readable result coverage was limited.

The [live arXiv abstract](https://arxiv.org/abs/2610.03111) confirms submission on 2 October 2026 and the five positive families. A direct [arXiv search](https://arxiv.org/search/?query=Jacobi-Stirling&searchtype=all&abstracts=show&order=-announced_date_first&size=50) returned 23 results with MW26a newest. The direct API query `https://export.arxiv.org/api/query?search_query=all%3A%22Jacobi-Stirling%22&sortBy=submittedDate&sortOrder=descending&max_results=50` also returned MW26a as newest. The web-tool cached search page omitted MW26a and had 22 results; direct HTTP reconciled that stale view. No matching arXiv refutation was found in this bounded query. Saved files: `research/arxiv-2610.03111.html`, `research/arxiv-search.html`, `research/arxiv-api.xml`.

## RealRooted reference definitions

The requested catalogue URL now redirects by HTML refresh to [Jacobi–Stirling numbers and descent polynomials](https://peralexandersson.github.io/RealRooted/families/jacobi-stirling/). The direct page was retrieved and still presents the five-family positive MW theorem. Its continued positive presentation is not evidence against the public negative examples above.

GitHub main-tree snapshot: `05a61a81a863dfd199e4d98f57893deedea185cd`. Inspected source files:

- [Basic.lean](https://github.com/PerAlexandersson/RealRooted/blob/05a61a81a863dfd199e4d98f57893deedea185cd/RealRooted/CombinatorialExamples/JacobiStirling/Descent/Basic.lean): `insertion L f = (1 + C L * X) * f + X * (1-X) * f.derivative`; `descentPoly` recursively intersects `S` with `[1,k]`, using `L=3*k-|S∩[1,k]|` at the next label. `IsGood` abbreviates `SimpleNegRooted`. It explicitly says the combinatorial permutation model is not formalized and the recurrences are definitions.
- [Comparison.lean](https://github.com/PerAlexandersson/RealRooted/blob/05a61a81a863dfd199e4d98f57893deedea185cd/RealRooted/CombinatorialExamples/JacobiStirling/Descent/Comparison.lean): `StrictInterleave` strengthens `StrictInterl` by forbidding common roots.
- [Families.lean](https://github.com/PerAlexandersson/RealRooted/blob/05a61a81a863dfd199e4d98f57893deedea185cd/RealRooted/CombinatorialExamples/JacobiStirling/Descent/Families.lean) and [RealRooted.lean](https://github.com/PerAlexandersson/RealRooted/blob/05a61a81a863dfd199e4d98f57893deedea185cd/RealRooted/CombinatorialExamples/JacobiStirling/Descent/RealRooted.lean): positive common-interlacing and nonnegative-combination results for the five stated families.

These are references only; no dependency was added and nothing in RealRooted was built.

The supplied verifier's iterative `cur_len` agrees with the reference `L`: immediately before label `j`, each of the `j-1` processed labels contributes 3 to the word length, except each deletion removes one, so `cur_len=3*(j-1)-|S∩[1,j-1]|`. A deleted bar applies `D_cur_len` once and raises length by 2; a retained bar applies `D_(cur_len+1)∘D_cur_len` and raises length by 3. Thus the recurrences are mathematically identical with the same composition order.

## Implication for packaging

Proceed with the exact five supplied witnesses, coefficient equality proofs, and scoped kernel certificates, but prominently credit the November 24 prior obstruction and prior `(13,7)` example. The present additional payload is the supplied weight-155 certificate, the other four specified witnesses, the exhaustive small-`k` computational minimum certificate, and whatever Lean results actually compile. Do not claim any of these incremental items is exclusively novel merely because a bounded search did not find it. This work refutes an extension of MW26a, not the theorem as MW26a states it.
