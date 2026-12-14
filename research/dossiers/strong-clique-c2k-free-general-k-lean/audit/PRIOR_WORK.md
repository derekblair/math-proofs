# Prior-work search record — transcription

This is a verbatim transcription of the “Prior work” section of this dossier's
`README.md` at PR #220 head `3c746ac9fa6d8e3333ba82e6a403212740909988`.
The forward-fix session on bakkie did not repeat these searches, inspect additional
papers, or independently establish the historical search results. The original
separate search log was not recovered. Dates, findings, and limitations below are
claims transcribed from that README, not fresh observations.

## Transcribed README section

The searches (`audit/PRIOR_WORK.md`) ran on 2026-11-30, 04:46–04:52 PST, and were re-checked at about 08:20 PST. They used:
- web search;
- the arXiv API (newest first);
- OpenAlex forward citations of CvBKP (Indag. Math. 2020) and CCKP (JGT 2021), with all titles inspected.

Findings:
- CvBKP Conjecture 7, and CCKP's equivalent form (2k − 1)Δ − C(2k − 1, 2), is described as open everywhere found. No proof was
  found for any k ≥ 3 and any range of Δ, large Δ included.
- The best published C₂ₖ-free bounds found are:
  - 10k²(Δ − 1) (CvBKP Thm 8(ii));
  - (2k − 1)Δ + (2k − 1)² (CCKP Thm 1.5);
  - (2k − 1)(Δ − 1) + 2 under the stronger hypothesis {C₂ₖ, C₂ₖ₊₁, C₂ₖ₊₂}-free (CvBKP Thm 8(iii)).
- The newest related preprint found is Kumar–Mohar–Pragada (arXiv:2607.02698, July 2026), a general Δ² bound. It does not
  address C₂ₖ-free graphs.
- No formalization of strong-clique bounds in any proof assistant was found.
- **Caveats:**
  - Google Scholar, MathSciNet and zbMATH were not used.
  - Paywalled journal versions were not read; the arXiv versions were.
  - OpenAlex citation coverage is incomplete.
  - Unindexed or very recent manuscripts and theses cannot be excluded.

  So "new" here means "not found by these searches".
