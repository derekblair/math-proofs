# Prior-work search: whole k = 3, Delta >= 5 result and general-k large-Delta statements (2026-11-30 ~04:46-04:52 PST)
Done by the submitting session (no separate reviewer). Search only; no contact with anyone.
## Method
- Web search, several phrasings: "strong clique number C_{2k}-free (2k-1)(Delta-k+1) large maximum degree proof"; "strong clique
  C6-free maximum degree 5Delta-10 hairy K5"; "strong clique C_{2k}-free conjecture Cames van Batenburg Kang Pirot proved large
  Delta 2025/2026"; "hexagon-free graph strong edge coloring / strong clique".
- arXiv API, newest first: abstracts with "strong clique", "strong clique index", "strong chromatic index" AND cycle.
- OpenAlex forward citations of CvBKP (W2921972394, 10 citing works), CCKP arXiv (W3012632971, 2) and CCKP JGT (W3169953137, 2);
  all titles inspected. The erdosproblems.ai library card on CvBKP (read 2026-09-19 by its authors) was read.
- Lean side (for the unconditional-Delta = 5, 6 question): Lean's verified LRAT checker used by bv_decide.
## Findings
- Conjecture 7 of CvBKP (omega'_2 <= (2k-1)(Delta-k+1) for C_{2k}-free graphs; CCKP's form (2k-1)Delta - binom(2k-1, 2), stated
  for Delta >= 1) is still described as open everywhere found. No proof for any k >= 3 and any range of Delta, including large
  Delta, was found.
- Best published bounds found (unchanged since the #204 search): CvBKP Thm 8(ii) 10k^2(Delta-1); CCKP Thm 1.5
  (2k-1)Delta + (2k-1)^2 (all Delta >= 1); CvBKP Thm 8(iii) (2k-1)(Delta-1)+2 under {C_{2k}, C_{2k+1}, C_{2k+2}}-free.
  Bipartite version (Conj. 9) proved by CCKP in a stronger form.
- Lower side: CCKP note the conjecture fails for k = 2 (C5). CvBKP claim sharpness only for Delta >= 2k-2. Nothing found on
  failure for k >= 3 at small Delta (our #185 at Delta = 2k-2; the K4 example at k = 3, Delta = 3 is elementary).
- New items since 2026-11-29: none relevant (arXiv 2607.23462, cubic graphs with strong chromatic index 7; 2609.33945,
  strong chromatic index <= 57 for Delta <= 6; both about colouring, not C_{2k}-free cliques).
- No Lean (or other proof-assistant) formalization of strong-clique bounds was found.
- Lean has a verified LRAT checker (bv_decide), but for proofs of real size it runs as compiled code with an auto-generated
  axiom (v4.35+; previously Lean.ofReduceBool), because kernel reduction is too slow. So it would not make Delta = 5, 6 kernel-only.
## Conclusion
To our knowledge the k = 3, Delta >= 5 result (Delta >= 7 unconditional in Lean; Delta = 5, 6 conditional on certified UNSAT) is
new, and no general-k large-Delta theorem of the conjectured form is in the literature.
## Caveats
Google Scholar, MathSciNet and zbMATH not used; paywalled journal versions not read (arXiv versions read); OpenAlex citation
coverage is incomplete; unindexed or very recent manuscripts and theses cannot be excluded.
