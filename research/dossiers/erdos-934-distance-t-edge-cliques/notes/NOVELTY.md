# E934: novelty check (Round E, 2026-12-05; read-only searches only, nobody contacted)

**Question.** Is there any improvement after 2022 on CCJK's bound ω(L(G)^t) ≤ (3/2)Δ^t for t ≥ 3? Is there any similar Krein/Schur-product (Hadamard-PSD) argument for this problem?

**Answer (bounded negative finding, not a certificate).** We found **no** improvement on 3/2 for any t ≥ 3. The most recent sources (Jul–Dec 2026) still list (3/2)Δ^t as the best known upper bound. We also found **no** Krein/Schur-product argument applied to ω(L(G)^t) or h_t(Δ). The only spectral work on this problem gives eigenvalue-dependent bounds or Delsarte-LP bounds for distance-regular graphs. Neither gives a uniform Δ^t constant below 3/2.

## Sources checked

### erdosproblems.com #934 (read-only)
* https://www.erdosproblems.com/934 (page last edited 28 Oct 2025). Best upper bound listed: h_t(d) ≤ (3/2)d^t + 1 [CCJK22].
* https://www.erdosproblems.com/forum/discuss/934: 6 comments, 24 Mar–17 Aug 2026. Topics: the h_1(2) correction; Bitter Lemma's h_3(4)=71 (Lean+LRAT, github.com/bitterlemma/erdos-934); a pointer to arXiv:2608.03965; a note that KMP disproves both CCJK t=3 conjectures. None of them improves the upper constant.
* https://www.erdosproblems.com/forum/thread/934/proof-claims: 1 claim (S. Korsky, 29 Jul 2026), h_t(d) ≥ (1−o(1))d^t. This is a lower bound.

### Citations of CCJK (arXiv:2103.11898 / SIAM J. Discrete Math. 36 (2022) 939–950, doi:10.1137/21M1437354)
Semantic Scholar lists 5 citing papers:
* **arXiv:2607.02698**: Kumar, Mohar, Pragada (Jul 2026), https://arxiv.org/abs/2607.02698. Proves ω(L(G)^2) ≤ (2607/1987)Δ² (t=2 only). Disproves the CCJK t=3 conjectures, with liminf h_3(Δ)/Δ³ ≥ 253/225 ≈ 1.1244 via O_4 and the truncated Witt graph. **States explicitly that Theorem 1.8 (3/2)Δ^t "gives the best known upper bound on h_t(Δ) for t ≥ 3."** Asks (Problem 1.12) whether h_3(Δ) ≤ (253/225)Δ³.
* **arXiv:2608.03965**: Cames van Batenburg, Korsky (Aug 2026), "Asymptotically attaining the Moore bound", https://arxiv.org/abs/2608.03965. Builds graphs with line-graph diameter ≤ ℓ and (1+o(1))d^ℓ edges. These are lower bounds; no upper bound on ω(L(G)^t).
* **arXiv:2608.27253**: Isham et al., Kronecker products / polarity quotients, https://arxiv.org/abs/2608.27253. Vertex degree–diameter constructions.
* **arXiv:2506.20976**: Abiad, Reijnders, "Eigenvalue bounds for distance-edge colorings", https://arxiv.org/abs/2506.20976. Eigenvalue *lower* bounds for χ(L(G)^t).
* **arXiv:2210.05915**: Cranston, survey on strong edge-colouring, https://arxiv.org/abs/2210.05915.
Semantic Scholar also lists the h_3(4)=71 manuscript as citing Dębski–Śleszyńska-Nowak (doi:10.1137/21M1406970, the 1.75Δ^t bound, which predates CCJK).

### Spectral work closest to ours
* **arXiv:2610.13852**: Abiad, Coutinho, Kumar, Juliano, Tait (Oct 2026), "Clique and chromatic numbers of graph powers: spectral bounds and anticodes", https://arxiv.org/abs/2610.13852. Gives Wilf-type bounds in terms of q_1(G) (e.g. Thm 4.5), Delsarte/SDP anticode bounds (eq. 7.3: F ⪰ 0 in the Bose–Mesner algebra) for distance-regular graphs, and polynomial bounds. A full-text search finds no "Krein", "Schur" or "Hadamard", and no uniform constant below 3/2. Its Delsarte LP is the nearest technique, but it applies to association schemes, not to arbitrary bounded-degree G.
* BIRS 25w5432 report (2025), https://www2.birs.ca/workshops/2025/25w5432/report25w5432.pdf. Proposes "sharp eigenvalue bounds for ω(L(G)^t)" as an open problem and lists 0.629^tΔ^t / (3/2)Δ^t as the best known bounds.
* The Krein conditions themselves are classical (Scott 1973; Delsarte 1973; e.g. Haemers' notes, https://cage.ugent.be/~fdc/intensivecourse2/haemers2.pdf). As far as we found, our use of them is new. We test PSD-ness of G_ψ∘G_ψ on the clique core of an arbitrary graph, combined with a stability (near-extremal structure) argument.

### Other searches
* arXiv API, post-2022, with queries "distance-t"+"line graph", "distance-t chromatic index", "strong clique", "line graph"+"diameter at most", "Krein"+"clique", "distance edge colouring". Nothing beyond the above.
* WebSearch and Exa: "improved upper bound distance-t edge clique 3/2 Δ^t", "Krein condition Schur product clique line graph power". Nothing beyond the above.
* erdosproblems.ai wiki E0934 (updated Oct 2026), https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0934. Lists 3/2 as the general upper bound. Its 5 claim pages are all lower bounds or exact small values.
* erdosproblemaday.com/report/934 (28 Jul 2026). Calls the t=3 window [253/225, 3/2] "real"; "Existing CCJK machinery stops at 3/2 d^3".
* **Google Scholar: HTTP 403 (bot-blocked), so it was NOT checked.** This needs a browser.

## Consequence for our claim
If T_STABILITY is correct, ω(L(G)^3) ≤ (3/2 − 10⁻⁴⁴)Δ³ for Δ ≥ Δ₀ would be the first improvement of the 3/2 constant at t=3 that we can find. It is tiny. The interval it leaves, [253/225, 3/2 − 10⁻⁴⁴], is still essentially the whole gap. Status: independently AI-verified, not peer reviewed.

## Addendum 10 Dec 2026: missed prior art (Asaka-Astronage/erdos-934-786)
The December search above stated that (3/2)Δ^t is still the best known upper bound for t ≥ 3. **That statement is withdrawn.** A GitHub code search (found after the #311 miss) turned up
https://github.com/Asaka-Astronage/erdos-934-786 (created 2026-11-28, last pushed 2026-12-03; checked 2026-12-10), which claims
h_t(d) ≤ 1 + (3/2 − 2^−(t−1)/57)·d^t for t ≥ 3 (erdos-934-upper-bounds/LEADING-COEFFICIENT.md; working proof in leading-coefficient-proof.md; limsup h_3(d)/d³ ≤ 341/228).
The repository describes this as an AI-assisted working proof awaiting independent review and Lean formalization. It is unreviewed prior art for h_t.
Euler's read (project board) is that the argument does not extend as written to t-strong cliques (all-roots correlation step), so the ω(L(G)^t) constant of this dossier is not superseded; that read is unreviewed. The dossier now claims partial progress on the clique version only and makes no h_t claim.
