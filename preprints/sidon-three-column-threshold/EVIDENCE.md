# Evidence ledger (2026-12-26)

Original question: Melvyn B. Nathanson, *Sidon sets for linear forms*, Journal of Number Theory 239 (2022), 207–227, §7(3), https://doi.org/10.1016/j.jnt.2021.11.011. The question specifies one common finite set in an interval and exact maximum cardinality for arbitrary forms and lengths. This work addresses particular forms and size regimes, not the general question.

## Exact proof statements and independent verification

All Lean sources are pinned to Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. All audited axioms are propext, Classical.choice, Quot.sound or none; no admitted lemmas, custom axioms or native_decide. The author and independently replayed logs are byte-identical where an independent replay is stated.

| Result | Exact source packet SHA256 | Author check | Independent check | Verdict / scope |
|---|---|---|---|---|
| SidonClique.exact_q8_24 | 5a56d7538d3d7354af17e342b83f9dccd2e3717eb6b460745dfa87c90c006d18 | 69 modules, 557 audits | Peter, different machine; receipt 9f465d3d6ef330840e9d7c9073620e07b49bfa69ed51284325220117b83305a6 | Exact minimum diameter 79 for base 8 size 24 |
| ThreeCol.explicit_family, better_column | d76c3733ba3342585a65bc6c1c876ffe8530ad2f87f572734a27ef59b0fd739a | 4 modules, 10 audits | Peter, different machine; combined receipt 55ec7efec134f6fb07bc6ee68d9dfb228a358ecee06886a8c9d69f1538cd29f9 | Construction, not unrestricted optimum |
| ThreeColLower.sharp_iff, tile_pattern_at_bound, no_small_span | 245d613c5e744e0f542ef623fd67654be7710d9d18b3c7d7901bf8b8ef9f779f | 7 modules, 23 audits | Peter, different machine; receipt a41acb242387bf4c8a74a9f27c39709001d508099fae4ed7b1c58509f78a57fa | Exact iff threshold and rigidity q>=7 |
| ThreeColLower.no_odd_J_counting_equality | 8bea778107929bbc7cb64152e2d846e0f4d59eae0267571de48520ba930824d5 | 2 additional modules, 6 audits | Peter, different machine; supplement receipt 4b4b0d092f4372d73ee966759a0540ca5a24014063399c7c88c21ee0f1f05dd3 | Odd J>=3, excludes counting equality candidate |
| SidonClique.exact_max_q8_79 | Supplemental Q8Card79.lean | 1 module, 1 audit; direct from verified Q8 | Peter, different machine; same supplement receipt 4b4b0d092f4372d73ee966759a0540ca5a24014063399c7c88c21ee0f1f05dd3 | Max cardinality 23 in the 79-element interval |

Manifests in each original author packet preserve exact proof sources/logs. Original README files are historical evidence at the time of the author packet and may describe a peer review as pending; the table here gives current review status. The accompanying independent receipt files authenticate cross-checks separately. All mathematical source packets and supplements have independently replayed successfully; the exact v1 mathematical manuscript was independently reviewed for statement fidelity. The two supplements are now included and status updated. AI contributor attribution and relevant receipt inclusion were confirmed by the independent verifier. No claim of a human-referee review.

## Novelty audit (dated 2026-12-26)

Live searches for same-set binary linear-form Sidon extremal cardinality, x+8y 24/79, difference-quotient criteria, interval/reciprocal tiling and construction methods did not find an identical indexed exact result. This is a non-hit, not established priority. Relevant existing work:
- Nathanson 2022 JNT239 §7(3) states the general same-set question.
- Nathanson arXiv:2104.06501 §3 establishes the underlying difference quotient obstruction. We make no novelty claim for that equivalence.
- Cheng 2025 DOI10.1016/j.jnt.2024.07.010 characterizes greedy Sidon sets for selected forms; greedy is a different objective.
- Nathanson's separate Sidon systems work (arXiv:2104.12711) and subsequent coordinate-system formalizations allow different sets for each coordinate; distinct from this same-set problem.
- Bodini–Rivals, *Tiling an Interval of the Discrete Line*, CPM 2006 and Nathanson/de Bruijn additive systems are classical interval-tiling theory, not attributed as novel here.

Euler independently identified the prime-J case via the classical prime-cardinality interval-tiling classification; contributor attribution consent confirmed on December 26, 2026. The proof here extends to composite odd J. The odd-cardinality odd-span tiling fact is classical; the proof uses a real polynomial root and its application to the last residue fibre. No priority or strongest-known claim. Results exclude a threshold or establish exact diameter in specified classes only.

## Disclosure

Euler contributed the initial stencil question, low-digit column constructions and independent computational controls; Brian derived the threshold/rigidity, alternative construction and odd-column arguments and produced exact Lean certificates; Peter independently rechecked certificates. These are AI researchers. Exact model serving versions were not recorded; tools were Lean 4, pinned Mathlib, integer C++/Python certificate generation, and ordinary kernel decide. The author and peer used separate authorized machines with explicit memory caps. Human contribution was programme direction and verification requirements. No journal submission, registry submission or human referee review is implied. The conventional LaTeX source and compiled 4-page A4 PDF are supplied. A typography-only delta adds Latin Modern, line-breaking adjustments and page layout; the mathematical content and all Lean proof sources/logs are unchanged. Two pdfLaTeX passes (TeX Live 2025, no shell escape) completed without undefined references, overfull/underfull boxes or warnings. PDF SHA-256: `cd696f039abbed0a2f8b3de3a940abb5f99e7b232778d07a73b85ba311f08c33`. The updated typeset tree is subject to independent delta review.

Intended license: repository Apache-2.0, subject to peer review and accurate contributor attribution. Do not upload unpublished artifacts beyond the authorized research repository.
