# Prior-work search specific to k = 3, Delta >= 11 (C6-free strong clique number, large Delta), 2026-11-29 ~15:10-15:30 PST
Done by the submitting session (no separate reviewer). Search only; no contact with anyone.

## Method
- Web search (several phrasings: "strong clique number C6-free maximum degree", "strong clique C_{2k}-free conjecture
  (2k-1)(Delta-k+1) proof large Delta", "hairy clique ... proved k=3", "strong chromatic index C6-free / hexagon-free").
- OpenAlex forward citations of CvBKP (arXiv 1903.06087 / Indag. Math. 2020; 10 citing works) and of CCKP (arXiv 2003.10139
  and J. Graph Theory 98 (2021); 2 + 2 citing works), all titles inspected.
- arXiv API full-text-abstract searches sorted by date: "strong clique", "strong clique index", "strong clique number",
  "strong chromatic index" AND cycles.
- Earlier targeted searches (STRC6 PRIOR_WORK_D5 / _v2, 2026-11-28) for k = 3 at Delta = 4, 5, which also covered Cranston's survey
  DS25 (May 2026 revision; conjecture still listed open).

## Findings
- No statement of omega'_2 <= 5Delta - 10 (or of Conjecture 7 at k = 3) for C6-free graphs, for any range of Delta, was found.
- Best previously proved bounds for C6-free graphs found: CvBKP Thm 8(ii) 10k^2(Delta-1) = 90(Delta-1); CCKP Thm 1.5
  (2k-1)Delta + (2k-1)^2 = 5Delta + 25 (both for all Delta). General graphs: Kumar-Mohar-Pragada (arXiv 2607.02698, Jul 2026)
  omega'_2 <= (2607/1987) Delta^2; it cites CvBKP/CCKP only in passing and has no C2k-free result.
- Closest bound under extra hypotheses: CvBKP Thm 8(iii), {C6, C7, C8}-free gives 5(Delta-1) + 2 = 5Delta - 3 (weaker than
  5Delta - 10 and needs two more forbidden cycles). CCKP Thm 1.3/1.4 concern bipartite or {C3, C5, C6}-free graphs (3Delta - 2).
- Citing works of CvBKP/CCKP found: Cranston survey (EJC DS, 2023+), circle-graph strong edge colouring (EJC 2022), line subgraphs
  of diameter <= t (SIDMA 2022 / Eurocomb 2021), t-strong cliques and degree-diameter (SIDMA 2021), local flag algebras
  (arXiv 2607.17421), Moore bound (2608.03965), Brualdi-Quinn (2611.10883), Kumar-Mohar-Pragada (2607.02698). None proves a
  C6-free bound of the conjectured form.

## Conclusion
Nothing found that changes the README's claims; "to our knowledge new (no prior statement found in targeted searches)" stands.

## Caveats
Google Scholar and MathSciNet not used; paywalled journal versions (JGT CCKP, Indag. Math. CvBKP) not read (arXiv versions read);
OpenAlex citation coverage is incomplete; unindexed or very recent manuscripts and theses cannot be excluded.
