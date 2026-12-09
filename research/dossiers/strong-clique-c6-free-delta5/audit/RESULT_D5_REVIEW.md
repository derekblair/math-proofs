# Independent Review of `STRC6/RESULT_D5.md`

- **Date:** 2026-11-28 (PST)
- **Reviewer Role:** Fresh, independent reviewer (read-only across `/workspace/research/STRC6/` except writing this review `RESULT_D5_REVIEW.md` and `RESULT_D5_REVIEW.md.sha256`; scratch isolated in `/tmp/r5rev/`; no SAT runs, no edits to `RESULT_D5.md` or any source document).
- **Reviewed Target:** [`STRC6/RESULT_D5.md`](file:///workspace/research/STRC6/RESULT_D5.md) (`sha256: 8173357ddc32eb508f7146e92b429130d9a08b4e787567f606f32303562e148e`, 122 lines).
- **Checked Against:** [`d5_batch/AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md), [`d5_batch/BATCH_REPORT.md`](file:///workspace/research/STRC6/d5_batch/BATCH_REPORT.md), [`d5_batch/SoundnessC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean), [`d5_batch/HairyK5.lean`](file:///workspace/research/STRC6/d5_batch/HairyK5.lean), [`d5_batch/LeavesD5.lean`](file:///workspace/research/STRC6/d5_batch/LeavesD5.lean), [`d5_batch/BridgeD5.lean`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean), [`d5_batch/CNFC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean), [`d5_batch/EmitC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean), [`d5_batch/CutsD5_r5.lean`](file:///workspace/research/STRC6/d5_batch/CutsD5_r5.lean)–[`CutsD5_r10.lean`](file:///workspace/research/STRC6/d5_batch/CutsD5_r10.lean), [`d5_lemmas/VERIFY.md`](file:///workspace/research/STRC6/d5_lemmas/VERIFY.md), [`d5_lemmas/OPathFreeD5.lean`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean), [`d5_lemmas/ProfileSortD5.lean`](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean), [`D5_NEXT_PLAN.md`](file:///workspace/research/STRC6/D5_NEXT_PLAN.md), [`PRIOR_WORK_D5.md`](file:///workspace/research/STRC6/PRIOR_WORK_D5.md), [`RESULT_A.md`](file:///workspace/research/STRC6/RESULT_A.md), [`RESULT_B4.md`](file:///workspace/research/STRC6/RESULT_B4.md), [`VERIFY_B4.md`](file:///workspace/research/STRC6/VERIFY_B4.md), [`VERIFY_A.md`](file:///workspace/research/STRC6/VERIFY_A.md), [`PRIOR_WORK_ERRATA.md`](file:///workspace/research/STRC6/PRIOR_WORK_ERRATA.md), `/workspace/research/L149/*.lean`, [`d5_batch/archive_tmp_D5BATCH/SOURCE_SHA256.txt`](file:///workspace/research/STRC6/d5_batch/archive_tmp_D5BATCH/SOURCE_SHA256.txt), and primary LaTeX/PDF sources (`arXiv:1903.06087v1`, `hal-04245515v1`, `arXiv:2003.10139v1`, Cames van Batenburg 2018 PhD thesis, `arXiv:2210.05915v4`).

---

## Executive Summary

The underlying mathematical result, Lean 4 formalization, 180-leaf `cake_lpr` certification, 367-file proof archive, and hairy-$K_5$ sharpness witness are **sound and verified**. However, `RESULT_D5.md` contains **2 HIGH**, **5 MEDIUM**, and **5 LOW** documentary/factual issues — most importantly:
1. Claiming the result *"settles the $k = 3, \Delta = 5$ case of that conjecture, in its favour"* when all four published statements of the conjecture cover $\Delta = 2k - 2$ and are **false as stated** (`RESULT_A.md`), together with an unresolved direct contradiction in `RESULT_B4.md:54` (*"The $\Delta \le 5$ value 15 ... is open and not proved by us"*);
2. Describing hairy $K_5$ as *"the $\Delta = 5$ analogue of '$K_\Delta$ plus pendant edges'"* (confusing $2k - 1$ with $\Delta$; $K_\Delta$ contains $C_6$ for $\Delta \ge 6$);
3. Two mistyped truncated SHA-256 hashes (`EmitC6_D5.lean` on line 63, `l149/CNF6.lean` on line 82);
4. Falsely stating that the D5 proof imports `CNF6.lean` (none of the 25 D5 modules import `CNF6.lean`);
5. Inaccurately describing `HairyK5.lean` as *"all by `decide` in the kernel"* and overstating `d5_serializer.py` (builder-written) as *"an independent Python serializer"*.

All 12 numbered findings below include exact quotes and drop-in replacement text.

---

## Section 1. Verbatim Conjecture Statements & Cross-File Reconciliation (Brief Item 1)

All four primary sources were read directly from their LaTeX sources or open-access PDFs (arXiv API checked on 2026-11-28 confirms `1903.06087v1` and `2003.10139v1` have no later versions, and `2210.05915v4` is the May 29, 2026 revision):

### 1.1 Verbatim Primary Quotes

1. **Cames van Batenburg–Kang–Pirot (`arXiv:1903.06087v1`, [`strongclique_subm.tex:147-152`](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex#L147-L152); verbatim identical in HAL deposit [`hal_04245515.pdf`](file:///workspace/research/STRC6/sources/hal_04245515.pdf), p. 3, *Indag. Math.* 31(1):64–82, 2020):**
   > **Conjecture 7.** For a $C_{2k}$-free graph $G$ with $\Delta_G = \Delta$, $\omega_2'(G) \le (2k-1)(\Delta - k + 1)$.
   >
   > If true, this is sharp (for $\Delta \ge 2k - 2$) by considering some clique on $2k - 1$ vertices, to each vertex of which is attached $\Delta - 2k + 2$ pendant edges. We refer to this construction as a *hairy* clique of order $2k - 1$.
   - **Hypotheses:** Subgraph-$C_{2k}$-free (`strongclique_subm.tex:94`). **No explicit lower bound on $\Delta$** in the conjecture statement (NOT $\Delta \ge 2k - 1$, NOT "sufficiently large"); sharpness explicitly starts at **$\Delta \ge 2k - 2$**.
   - **Exact bound:** $\omega_2'(G) \le (2k - 1)(\Delta - k + 1)$ ($= 10$ at $k = 3, \Delta = 4$; $= 15$ at $k = 3, \Delta = 5$).

2. **Cho–Choi–Kim–Park (`arXiv:2003.10139v1`, [`Main_2020_3_22.tex:181-187`](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L181-L187); published *J. Graph Theory* 98(2):326–341, 2021):**
   > **Conjecture 5** ([CKP20]). For a $C_{2k}$-free graph $G$ with $\Delta(G) \ge 1$, $\omega_S(G) \le (2k-1)\Delta(G) - \binom{2k-1}{2}$.
   >
   > If Conjecture 5 is true, then it is sharp as exhibited by the following graph $H$: attach $\Delta(H) - (2k - 2)$ pendent edges to each vertex of a complete graph on $2k - 1$ vertices. When $k = 2$, however, Conjecture 5 is false, since a $5$-cycle is $C_4$-free and the entire graph is a strong clique with five edges. For other values of $k$, Conjecture 5 seems plausible.
   - **Hypotheses:** Subgraph-$C_{2k}$-free (`Main_2020_3_22.tex:83`), explicit **$\Delta(G) \ge 1$** (NOT $\Delta \ge 2k - 1$, NOT "sufficiently large"). Explicitly flags only $k = 2$ ($C_5$ at $\Delta = 2$) and calls other $k$ "plausible".
   - **Exact bound:** $(2k - 1)\Delta(G) - \binom{2k - 1}{2} = (2k - 1)(\Delta(G) - k + 1)$.

3. **Wouter Cames van Batenburg (2018 PhD Thesis, *Cliques, Colours, Clusters*, Radboud Univ. Nijmegen, [`cvb_thesis.pdf`](file:///workspace/research/STRC6/sources/cvb_thesis.pdf), Ch. 4.1.2, p. 58):**
   > More generally, for an integer $k \ge 1$, we define the hairy clique $H_k$ as the graph consisting of a clique on $k$ vertices, each of which has $\Delta - k + 1$ neighbours of degree $1$ outside the clique. Note that all edges of $H_k$ are within distance two, so $\omega(L(H_k)^2) = |E(H_k)| = k\left(\Delta - \frac{k-1}{2}\right)$.
   >
   > **Conjecture 4.1.8.** Let $k \ge 1$ be an integer. Let $G$ be a graph of maximum degree $\Delta \ge \max(4, k - 1)$. Suppose that either $G$ is $P_{k+3}$-free, or $k + 1$ is even and $G$ is $C_{k+1}$-free. Then
   > $$\omega(L(G)^2) \le \omega(L(H_k)^2) = k\left(\Delta - \frac{k-1}{2}\right).$$
   - **Hypotheses:** Subgraph-$C_{k_{\text{th}}+1}$-free (or $P_{k_{\text{th}}+3}$-free; p. 57). Re-indexing $k_{\text{th}} = 2k - 1$ (so $k_{\text{th}} + 1 = 2k$ is even) gives explicit **$\Delta \ge \max(4, 2k - 2)$** (NOT $\Delta \ge 2k - 1$, NOT "sufficiently large").
   - **Exact bound:** $(2k - 1)(\Delta - k + 1)$, explicitly asserted sharp via $H_{2k-1}$.

4. **Daniel W. Cranston (EJC Dynamic Survey DS25, `arXiv:2210.05915v4`, May 29, 2026, `/tmp/r5rev/ds25/squares-survey-new_E-JC-ver2a.tex:1843-1848` and open-problem list `:3088-3091`):**
   > **Conjecture** ([CvBKP], `\label{CvBKP-conj}`). If $G$ is $C_{2k}$-free with $\Delta \ge \max\{4, 2k - 2\}$, then $\omega^s(G) \le (2k - 1)(\Delta - k + 1)$.
   >
   > If true, Conjecture~\ref{CvBKP-conj} is sharp: start with $K_{2k-1}$ and add $\Delta - 2k + 2$ pendant edges at each clique vertex.
   >
   > *(Open-problems list, L3088–3091):* If $G$ has no cycle on $2k$ vertices, then $\omega^s(G) \le (2k - 1)(\Delta - k + 1)$. (Recall that $\omega^s(G)$ is the clique number of the line graph of $G$.) [*sic*] This bounds [*sic*] is best possible, as explained in the text. This is Conjecture~\ref{CvBKP-conj}.
   - **Hypotheses:** Subgraph-$C_{2k}$-free (L1806–1807), explicit **$\Delta \ge \max\{4, 2k - 2\}$** (NOT $\Delta \ge 2k - 1$, NOT "sufficiently large").
   - **Exact bound:** $\omega^s(G) \le (2k - 1)(\Delta - k + 1)$, sharp via hairy $K_{2k-1}$ ($G_{2k-1, \Delta}$ in L2391–2393).

### 1.2 Reconciliation with `RESULT_A.md` and `RESULT_B4.md`

- Every single one of the four published versions covers **$\Delta = 2k - 2$ for every $k \ge 3$** (Thesis Conj. 4.1.8 and DS25 explicitly start at $\Delta \ge \max\{4, 2k - 2\}$; CvBKP Conj. 7 states no lower bound and claims sharpness for $\Delta \ge 2k - 2$; CCKP Conj. 5 states $\Delta(G) \ge 1$).
- By [`RESULT_A.md`](file:///workspace/research/STRC6/RESULT_A.md), the family $G_k$ ($k \ge 3$, $\Delta(G_k) = 2k - 2$, $C_{2k}$-free) achieves $\omega'_2(G_k) = 2k^2 - 3k + 2 = (2k - 1)(\Delta - k + 1) + 1$, refuting **all four published statements as stated** at $\Delta = 2k - 2$ for every $k \ge 3$ (and at $k = 3, \Delta = 4$, [`RESULT_B4.md`](file:///workspace/research/STRC6/RESULT_B4.md) establishes the exact maximum $\max \omega'_2 = 11 > 10$).
- Therefore, the conjecture **as published** is **FALSE**, and `RESULT_D5.md` **must not** claim to *"settle the $k = 3, \Delta = 5$ case of that conjecture, in its favour"*.
- The logically accurate statement is: **all four published versions of the conjecture are false as stated at $\Delta = 2k - 2$ (`RESULT_A.md`); what remains open is the repaired conjecture restricting the formula $(2k - 1)(\Delta - k + 1)$ to $\Delta \ge 2k - 1$ (or sufficiently large $\Delta$). At $k = 3, \Delta = 5$, $15$ is the value the conjectured formula gives, and `RESULT_D5` confirms that the formula holds and is sharp at $(k = 3, \Delta = 5)$ — the first degree of the repaired range $\Delta \ge 2k - 1$ at $k = 3$ — whereas at $\Delta = 4$ it fails ($11 > 10$, `RESULT_A`/`RESULT_B4`).**

---

## Section 2. Independent Verification of Sharpness Witness, Lean Bridge, Hashes & Archive (Brief Items 2–3)

1. **Independent Sharpness Witness Check (`/tmp/r5rev/check_hairy_k5.py`, Brief Item 2):**
   - Independently constructed the graph from [`RESULT_D5.md:7-10`](file:///workspace/research/STRC6/RESULT_D5.md#L7-L10) ($K_5$ on $\{0,2,3,4,5\}$ plus pendant edges $0\text{–}1, 2\text{–}6, 3\text{–}7, 4\text{–}8, 5\text{–}9$) and compared against both `hairyK5Adj` ([`HairyK5.lean:13-23`](file:///workspace/research/STRC6/d5_batch/HairyK5.lean#L13-L23)) and `hairyK5EdgePairs` ([`HairyK5.lean:41-43`](file:///workspace/research/STRC6/d5_batch/HairyK5.lean#L41-L43)): **exact graph & edge-set identity**.
   - Verified $|V| = 10$, $|E| = 15$, degree map `{0:5, 1:1, 2:5, 3:5, 4:5, 5:5, 6:1, 7:1, 8:1, 9:1}` ($\Delta = 5$), simple cycle lengths present strictly `{3, 4, 5}`, **0** valid 6-cycles across all $10!/4! = 151{,}200$ 6-permutations, and $L(G)$-distance distribution across all $15 \times 15 = 225$ ordered edge pairs `{0: 15, 1: 100, 2: 110}` ($\max \operatorname{dist}_{L(G)} = 2$, matching `StrongAdj`).
   - Verified `Erdos149.hairyK5_sharpness` ([`SoundnessC6_D5.lean:119-124`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean#L119-L124)) uses Mathlib `SimpleGraph.Walk.IsCycle` for $C_6$-freeness (`¬ ∃ (u : Fin 10) (p : hairyK5.Walk u u), p.IsCycle ∧ p.length = 6`), Mathlib `hairyK5.maxDegree ≤ 5`, Mathlib `STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15` (`G.lineGraph.edist ≤ 2`), and `hairyK5Edges.card = 15`, with **zero `native_decide`** — see **F6** for inaccuracies in `RESULT_D5.md:13` and **F3** for the mathematical error in `RESULT_D5.md:18`.

2. **Lean Statement, 13-Cell / `(18,9)` Elimination, TCB, L149, Hashes & Archive (Brief Item 3):**
   - **Lean statement diff:** Semantically identical to `SoundnessC6_D5.lean:101-111`, but not verbatim exact — see **F8**.
   - **13-cell & `(18,9)` elimination (`RESULT_D5.md:34-39`):** **Accurate.** Verified against `OPathFreeD5.lean:1307-1394`, `ProfileSortD5.lean:789-831`, `LeavesD5.lean:144-207`, `BridgeD5.lean:60-358`, `d5_lemmas/VERIFY.md:83`, and `D5_NEXT_PLAN.md:48-51`. Exactly 13 cells of `casesD5` (72 cells) — `(21,8), (22,8), (17..23,9), (18,10), (20,10), (22,10), (24,10)` — are eliminated in Lean by `(e1)` `c6free_O_bounds_d5` (`lemma4_bounds_5_16_c6_tight`), leaving 59 cells `casesD5C6`; `(18,9)` is one of those 13, so the Lean proof does not rely on `D5_REENCODE.md`'s earlier `(18,9)` SAT run; `(16,9,(1,3,3))` is excluded in Lean by `lemma4_bounds_5_16_c6_tight`; `leavesD5List_covered` covers all 180 leaves (`7+12+90+52+15+4`); `CutsD5_r5..r10.lean` contain exactly `28+1156+840+496+103+0 = 2,623` residual cuts, all proved sound in Lean (`c6CutClauseD5_sound`, `filter_validC6Tuple_all`).
   - **All 41 SHA-256 references in `RESULT_D5.md` recomputed:** **39/41 match**, **2 mismatches** (`EmitC6_D5.lean` on line 63 and `l149/CNF6.lean` on line 82) — see **F4**.
   - **L149 reliance (`RESULT_D5.md:79-94`):** `CNF6.lean` is **not imported** by any D5 module (see **F5**), and the diff table descriptions for `Reduction6.lean` / `Soundness.lean` are inaccurate (see **F9**). Verified `INPUT_HASHES.sha256` passes `33/33 OK`, `cake_lpr.sha256` passes `4/4 OK`, and `/workspace/research/L149/*.lean` originals are untouched.
   - **Archive (`RESULT_D5.md:116-119`):** **Verified.** `sha256sum -c SOURCE_SHA256.txt.sha256` → `OK` (`fbaadfb5516f0bf0c53507eb48cee1616ef528226b59c46fee1b15032e9d06aa`); `sha256sum -c SOURCE_SHA256.txt` → **`367/367 OK`**; cross-check against `manifests/lean_cnf_sha256.txt` (`180/180 OK`) and `manifests/lean_lrat_xz_sha256.txt` (`180/180 OK`); `/tmp/D5BATCH/{cnf_lean,lrat_xz}` still present (`180` + `180` files); `du -sh` = `67M` (`69,321,300` bytes). Minor wording nit noted in **F12**.
   - **TCB & Condition 1 (`RESULT_D5.md:60-78`):** Condition 1 wording is plain and sound; see **F7** (builder vs independent serializer) and **F10** (`936 MB` vs `941 MB` auditor RSS and standalone Condition 1 wording).
   - **Novelty vs `PRIOR_WORK_D5.md`:** Bounds (`32, 33, 35, 27` and stronger-hypothesis bounds `12, 13, 15, 9, 14`) and `"to our knowledge new"` wording match `PRIOR_WORK_D5.md`; see **F11** for omitted caveats.

---

## Section 3. Numbered Findings

### F1 — HIGH: Misleading conjecture claim contradicting `RESULT_A.md` (plus source count)

- **Location:** [`RESULT_D5.md:43-46`](file:///workspace/research/STRC6/RESULT_D5.md#L43-L46)
- **Exact quote:**
  > - **Conjecture status:** 15 equals the conjectured value (2k−1)(Δ−k+1) = 5·3 at k=3, Δ=5 in three places: Cames van Batenburg thesis Conj. 4.1.8, CvBKP Conj. 7, CCKP Conj. 5.
  >   - Cranston's DS25 (May 2026 revision) still lists that conjecture as open.
  >   - So this result **settles the k=3, Δ=5 case of that conjecture, in its favour**. At Δ=4 (RESULT_A/B4) the conjectured 10 is exceeded (true value 11).
  >   - Wording for that is for Dee to decide; it is not checked beyond this prior-work report.
- **Issue:** As verified verbatim in Section 1, **all four** published versions — CvBKP Conj. 7 (no $\Delta$ lower bound; sharp for $\Delta \ge 2k - 2$), CCKP Conj. 5 ($\Delta(G) \ge 1$), Cames van Batenburg thesis Conj. 4.1.8 ($\Delta \ge \max(4, 2k - 2)$), and Cranston DS25 Conj. `\ref{CvBKP-conj}` ($\Delta \ge \max\{4, 2k - 2\}$) — include $\Delta = 2k - 2$ for every $k \ge 3$ and are therefore **false as stated** by `RESULT_A.md` ($G_k$ gives $(2k-1)(\Delta - k + 1) + 1$ for all $k \ge 3$ at $\Delta = 2k - 2$; at $k = 3, \Delta = 4$, `RESULT_B4.md` gives exact max $11 > 10$). Saying `RESULT_D5` *"settles the $k = 3, \Delta = 5$ case of that conjecture, in its favour"* implies the published conjecture is still standing and being confirmed, contradicting `RESULT_A.md`. In addition, line 43 counts *"three places"* while `RESULT_A.md:27-30` and `RESULT_B4.md:48` rightly count all **four** sources (including Cranston DS25).
- **Proposed replacement text (`RESULT_D5.md:43-46`):**
  > - **Conjecture status:** 15 equals the value given by the conjectured formula $(2k - 1)(\Delta - k + 1) = 5 \cdot 3$ at $k = 3, \Delta = 5$ across all four published formulations: Cames van Batenburg thesis Conj. 4.1.8 ($\Delta \ge \max(4, 2k - 2)$), CvBKP Conj. 7 (sharp for $\Delta \ge 2k - 2$), CCKP Conj. 5 ($\Delta \ge 1$), and Cranston's DS25 (May 2026 revision, Conj. `\ref{CvBKP-conj}`, $\Delta \ge \max\{4, 2k - 2\}$, still listed open in the literature).
  >   - Because all four published versions cover $\Delta = 2k - 2$ ($k \ge 3$), the conjecture **as published is false** (`RESULT_A.md`: $G_k$ beats the formula by $1$ at $\Delta = 2k - 2$ for every $k \ge 3$; at $k = 3, \Delta = 4$, `RESULT_B4.md` proves $\max \omega'_2 = 11 > 10$).
  >   - Our result **confirms that the formula $(2k - 1)(\Delta - k + 1)$ holds (and is sharp) at $k = 3, \Delta = 5$** — the first case of the repaired threshold $\Delta \ge 2k - 1$ at $k = 3$ — whereas at $\Delta = 4$ it fails. The repaired conjecture for $\Delta \ge 2k - 1$ remains open for $(k = 3, \Delta \ge 6)$ and all $k \ge 4$.
  >   - Final external wording for the conjecture framing is for Dee to decide.

---

### F2 — HIGH: Cross-document contradictions in `RESULT_B4.md`, `RESULT_A.md`, and `PRIOR_WORK_D5.md`

Every sentence in the three companion documents that contradicts `RESULT_D5.md` or misstates the reconciled conjecture picture is listed below:

1. **`RESULT_B4.md:54` (HIGH — direct contradiction with `RESULT_D5.md`):**
   - **Exact quote:**
     > `- The Δ ≤ 5 value 15 is also not found in prior work. It is open and not proved by us.`
   - **Proposed replacement text:**
     > `- The Δ ≤ 5 value 15 was likewise not found in prior work (at the time of RESULT_B4 it was open; it has since been proved and independently audited in STRC6/RESULT_D5.md).`

2. **`RESULT_A.md:36` (MEDIUM — stale status of the repaired conjecture):**
   - **Exact quote:**
     > `2. **Δ ≥ 2k−1 is not refuted.** Extending G_k gives at best a tie at Δ = 2k−1 and loses for larger Δ (PRIOR_WORK_ERRATA.md). The repaired conjecture for Δ ≥ 2k−1 remains open.`
   - **Proposed replacement text:**
     > `2. **Δ ≥ 2k−1 is not refuted.** Extending G_k gives at best a tie at Δ = 2k−1 and loses for larger Δ (PRIOR_WORK_ERRATA.md). The repaired conjecture for Δ ≥ 2k−1 remains open in general, with its base case (k = 3, Δ = 5, bound 15) now confirmed in RESULT_D5.md.`

3. **`PRIOR_WORK_D5.md:40` (MEDIUM — lumps all four conjectures under $\Delta \ge \max\{4, 2k - 2\}$ and omits `RESULT_A` refutation):**
   - **Exact quote:**
     > `| **CvBKP (2020) Conj. 7 / CCKP (2021) Conj. 5 / CvB Thesis Conj. 4.1.8 / DS25 Conj. \ref{CvBKP-conj}** | *Conjectured* ($C_{2k}$-free, $\Delta \ge \max\{4, 2k-2\}$; thesis also $P_{2k+2}$-free): $\omega'_2 \le (2k-1)(\Delta - k + 1)$ | **15** *(conj.)* | Conjecture only | Yes | **Matches** $15$ (unproved; first case of $\Delta \ge 2k - 1$) |`
   - **Proposed replacement text:**
     > `| **CvBKP (2020) Conj. 7 / CCKP (2021) Conj. 5 / CvB Thesis Conj. 4.1.8 / DS25 Conj. \ref{CvBKP-conj}** | *Conjectured* ($C_{2k}$-free; $\Delta$ unrestricted in CvBKP, $\Delta \ge 1$ in CCKP, $\Delta \ge \max\{4, 2k-2\}$ in Thesis & DS25; thesis also $P_{2k+2}$-free): $\omega'_2 \le (2k-1)(\Delta - k + 1)$ | **15** *(conj. formula)* | Published form refuted at $\Delta=2k-2$ (`RESULT_A`); repaired $\Delta\ge 2k-1$ open | Yes | **Matches** formula at $k=3, \Delta=5$ (first case of repaired $\Delta \ge 2k - 1$) |`

4. **`PRIOR_WORK_D5.md:15, 76, 104, 237` (LOW — tighter cross-reference to `RESULT_A.md`):**
   - **Line 15 exact quote:** *"The value **$15$** **matches** the unproved conjectured bound $(2k - 1)(\Delta - k + 1) = 5(5 - 3 + 1) = 15$ ... It is the first instance at $k = 3$ of the repaired threshold $\Delta \ge 2k - 1 = 5$ (after $\Delta = 4$ exceeded the conjectured value $10$ with $\max \omega'_2 = 11$ in RESULT_B4.md)."*
     - **Proposed edit:** Add `(which as published covers $\Delta = 2k - 2$ and is refuted there by RESULT_A.md)` after the four citations, and cite `RESULT_A.md` alongside `RESULT_B4.md`.
   - **Line 76 exact quote:** *"Note that at $\Delta = 4$, Conjecture 7 / Conj. 4.1.8 predicted $10$, which is falsified by $G_3$ ($\omega'_2 = 11$, RESULT_B4.md)."*
     - **Proposed edit:** Change `(ω'_2 = 11, RESULT_B4.md)` to `(ω'_2 = 11; RESULT_A.md refutes all four published versions at Δ = 2k - 2 for every k ≥ 3, and RESULT_B4.md proves max ω'_2 = 11 at k = 3, Δ = 4)`.
   - **Line 104 exact quote:** *"Conjecture 5 (`conj:general`, L181–188): $\omega_S(G) \le (2k - 1)\Delta(G) - \binom{2k-1}{2}$ for $C_{2k}$-free $G$. Evaluates to $5 \cdot 5 - 10 = \mathbf{15}$ at $k = 3, \Delta = 5$ (conjecture only; matches)."*
     - **Proposed edit:** Include CCKP's explicit hypothesis `with Δ(G) ≥ 1` and note `refuted as stated at Δ = 2k - 2 (k ≥ 3) by RESULT_A.md (and at k = 2, Δ = 2 via C_5, already noted by CCKP)`.
   - **Line 237 exact quote:** *"Both coauthor Wouter Cames van Batenburg (Oct 2025 forum comment, Aug 2026 preprint) and survey author Daniel Cranston (May 29, 2026 DS25) confirm Conjecture 7 remained completely open for all $k \ge 3$."*
     - **Proposed edit:** Clarify `remained open in the published literature for all k ≥ 3 (prior to our RESULT_A.md refutation at Δ = 2k - 2)`.

5. **`PRIOR_WORK_D5.md:142` (LOW — factual side note in `PRIOR_WORK_D5.md`):**
   - **Exact quote:** *"No exact value is known in the literature for general (non-bipartite) $C_{2k}$-free graphs ($k \ge 3$) at $\Delta = 5$ (nor at any $\Delta \ge 3$)."*
   - **Issue:** Overstates `nor at any Δ ≥ 3` across all $k \ge 3$: for $\Delta = 3$ and any $k \ge 4$, the 7-vertex $C_5$ blow-up has $|V| = 7 < 2k$ (hence is $C_{2k}$-free) with $\omega'_2 = 10$, matching Andersen (1992) / Horák–Qing–Trotter (1993) $\chi'_s \le 10$ for all $\Delta \le 3$ (and similarly at $\Delta = 4, k \ge 6$, the 10-vertex $C_5$ blow-up matches Kumar–Mohar–Pragada 2026's general bound $20$). Restrict the parenthetical to `for C_6-free graphs at any Δ ≥ 4` (or `in the non-trivial regime Δ ≥ 2k - 2`).

---

### F3 — MEDIUM: Mathematical error describing hairy $K_5$ as `"K_{Δ} plus pendant edges"`

- **Location:** [`RESULT_D5.md:18`](file:///workspace/research/STRC6/RESULT_D5.md#L18)
- **Exact quote:**
  > `- This graph contains C3, C4 and C5, so it is not excluded by C6-freeness. It is the Δ=5 analogue of "K_{Δ} plus pendant edges".`
- **Issue:** Incorrect formula: for $C_{2k}$-free graphs, the conjectured extremal hairy clique is **$K_{2k - 1}$** with $\Delta - (2k - 2)$ pendant edges at each core vertex (i.e., $K_5$ with $\Delta - 4$ pendant edges per vertex for $C_6$-free graphs, and $K_3$ with $\Delta - 2$ pendant edges per vertex for $C_4$-free graphs). Only at $\Delta = 2k - 1 = 5$ does the core order $2k - 1$ coincide with $\Delta$. For any $\Delta \ge 6$, "$K_\Delta$ plus pendant edges" contains $C_6$ and is not $C_6$-free.
- **Proposed replacement text (`RESULT_D5.md:18`):**
  > `- This graph contains C3, C4 and C5, so it is not excluded by C6-freeness. It is the Δ=5 instance of the conjectured C_{2k}-free extremal family "K_{2k−1} with Δ−(2k−2) pendant edges per vertex" (at k=3, K_5 with Δ−4 pendant edges per vertex).`

---

### F4 — MEDIUM: Two incorrect truncated SHA-256 hashes in `RESULT_D5.md`

- **Locations:** [`RESULT_D5.md:63`](file:///workspace/research/STRC6/RESULT_D5.md#L63) and [`RESULT_D5.md:82`](file:///workspace/research/STRC6/RESULT_D5.md#L82)
- **Exact quotes:**
  - Line 63: `2. **The Lean #eval DIMACS emitter** (EmitC6_D5.lean, sha256 6a1334c3…ff88), which writes cnfD5 p to the CNF files.`
  - Line 82: `- **One, CNF6.lean, is an unmodified copy** (sha256 1c2a2197…6bc36 = L149 original).`
- **Issue:** Independent SHA-256 recomputation across all 41 hash strings in `RESULT_D5.md` found 39 exact matches and 2 suffix typos:
  - `d5_batch/EmitC6_D5.lean` has actual SHA-256 `6a1334c33ed6f6f5c1920f794be1a2561e2c7d6addcac5e7cdb4ee8b65ff6a88` — ends in **`6a88`**, NOT `ff88` (which also contradicts line 104 of `RESULT_D5.md` itself!).
  - `l149/CNF6.lean` (and `/workspace/research/L149/CNF6.lean`) has actual SHA-256 `1c2a2197e56a48eaf4934c0331ed2f9a445d2f048bfe28ce1803c35d012afbc4` — ends in **`afbc4`** (`fbc4`), NOT `6bc36` (and see **F5**: `CNF6.lean` is not imported by the D5 proof anyway).
- **Proposed replacement text:**
  - Line 63: `2. **The Lean #eval DIMACS emitter** (EmitC6_D5.lean, sha256 6a1334c3…6a88), which writes cnfD5 p to the CNF files.`
  - Line 82: Remove or move to an explanatory note per **F5**; if cited at all, use `1c2a2197…fbc4`.

---

### F5 — MEDIUM: False claim that the D5 proof imports `l149/CNF6.lean`

- **Location:** [`RESULT_D5.md:80-88`](file:///workspace/research/STRC6/RESULT_D5.md#L80-L88)
- **Exact quote:**
  > The proof imports files from our earlier, separately verified L149 development via STRC6/l149/:
  > - **5 are minimal audited modifications.** They are identical to those in RESULT_B4.md and audited in VERIFY_B4 F1.
  > - **One, CNF6.lean, is an unmodified copy** (sha256 1c2a2197…6bc36 = L149 original).
  > ...
  > | CNF6.lean | 1c2a2197e56a48ea… | 1c2a2197e56a48ea… | unmodified |
- **Issue:** Inspecting every `import` statement across all 25 modules in `d5_batch/`, `d5_lemmas/`, `v2_B4/`, and `v2_B4/l149/` (and [`AUDIT.md:115-141`](file:///workspace/research/STRC6/d5_batch/AUDIT.md#L115-L141)) shows that **`CNF6.lean` is never imported anywhere in the D5 proof**. Only the 5 modified L149 files (`CNF.lean`, `Lemmas6.lean`, `Reduction.lean`, `Reduction6.lean`, `Soundness.lean`) are imported; they are byte-identical in `STRC6/l149/` and `STRC6/v2_B4/l149/` (the auditor rebuilt from `v2_B4/l149/`, which does not even contain `CNF6.lean`). `CNFC6_D5.lean` defines its own `profileUnitClausesD5` and `b1ZeroClausesD5` directly (inspired by `l149/CNF6.lean`, noted in comments on lines 7 and 19) without importing `CNF6`.
- **Proposed replacement text (`RESULT_D5.md:80-93`, combined with F9):**
  > The proof imports 5 files from our earlier, separately verified L149 development (byte-identical copies in `STRC6/l149/` and `STRC6/v2_B4/l149/`; the auditor rebuilt from `v2_B4/l149/`):
  > - **All 5 imported L149 files are minimal audited modifications**, identical to those in `RESULT_B4.md` and audited line-by-line in `VERIFY_B4.md` F1.
  > - Note: `STRC6/l149/CNF6.lean` is an unmodified copy of `/workspace/research/L149/CNF6.lean` (`sha256 1c2a2197…fbc4`, included in `INPUT_HASHES.sha256`), and `CNFC6_D5.lean` adapts its `profileUnitClauses`/`b1ZeroClauses` definitions directly, but `CNF6.lean` is **not imported** by any of the 25 compiled D5 modules.
  > - The L149 originals in `/workspace/research/L149/` are untouched.
  >
  > | file | L149 original sha256 | STRC6 copy sha256 | nature |
  > |---|---|---|---|
  > | CNF.lean | 4302512c335f89c7… | e7defebb7b452d3e… | targeted Mathlib imports only |
  > | Lemmas6.lean | 0c7ea84261be1b15… | d849ccce496079da… | targeted Mathlib imports only |
  > | Reduction.lean | 2fdfd1efd8bfb881… | e29dfb38560b731d… | targeted Mathlib imports only |
  > | Reduction6.lean | 7ef65ab95d9cad45… | f3ee8ad0d1e6b499… | `_inv` wrappers carrying hereditary predicate `P` (`C6Free`); internal `{V : Type*}`→`{V : Type}` |
  > | Soundness.lean | 74aa35b67e26fb05… | e58d706700fdcef7… | `_inv` wrapper (`sort_reduced_witness_inv`) and `_base` wrapper (`sorted_witness_sat_cnfGen_base`) |

---

### F6 — MEDIUM: Inaccurate proof-method and statement summary for `HairyK5.lean` / `hairyK5_sharpness`

- **Location:** [`RESULT_D5.md:13`](file:///workspace/research/STRC6/RESULT_D5.md#L13)
- **Exact quote:**
  > `- In Lean, unconditionally: Erdos149.hairyK5_sharpness (SoundnessC6_D5.lean:119, from HairyK5.lean, all by decide in the kernel, no native_decide). It states edge count 15, maxDegree ≤ 5, a Mathlib strong clique of size 15, and no Mathlib Walk.IsCycle of length 6.`
- **Issue:** Two inaccuracies:
  1. **`HairyK5.lean` is not "all by `decide` in the kernel".** While `HairyK5.lean` uses kernel `decide` (and zero `native_decide`) for `hairyK5Edges_card`, the degree bound inside `hairyK5_maxDegree`, the two boolean checks `hbool`/`hstr` inside `hairyK5_strongClique`, and the local degree helper `htwo` inside `hairyK5_c6Free`, both `hairyK5_strongClique` and `hairyK5_c6Free` rely substantially on standard tactic/Mathlib proofs (`STRC6.isStrongClique_iff_mathlib`, `c6Free_iff_no_walk_isCycle`, and a 40-line pigeonhole argument `Fintype.card_le_of_injective` mapping `Fin 6 → Fin 5`). Accordingly, `hairyK5_sharpness` has axioms `[propext, Classical.choice, Quot.sound]` (`AUDIT.md:145`), not pure axiom-free `decide` — though it is indeed completely unconditional inside Lean with zero `native_decide` and zero external SAT/LRAT dependencies.
  2. **`hairyK5_sharpness` states `hairyK5Edges.card = 15`**, i.e., the cardinality of the strong-clique edge set `hairyK5Edges` (proved `⊆ hairyK5.edgeSet` inside `STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15`), rather than explicitly stating `(hairyK5.edgeFinset).card = 15` (our independent check confirms `hairyK5Edges = E(hairyK5)`).
- **Proposed replacement text (`RESULT_D5.md:13`):**
  > `- In Lean, unconditionally (no external SAT/LRAT hypothesis, no native_decide, axioms [propext, Classical.choice, Quot.sound]): Erdos149.hairyK5_sharpness (SoundnessC6_D5.lean:119, from HairyK5.lean, proved using kernel decide plus standard Mathlib/pigeonhole tactics). It states hairyK5Edges.card = 15, hairyK5.maxDegree ≤ 5, a Mathlib strong clique STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15, and no Mathlib Walk.IsCycle of length 6.`

---

### F7 — MEDIUM: Overstatement of serializer independence (`d5_serializer.py`)

- **Location:** [`RESULT_D5.md:65`](file:///workspace/research/STRC6/RESULT_D5.md#L65)
- **Exact quote:**
  > `- All 180 files are byte-identical to an independent Python serializer and to the auditor's own re-emission.`
- **Issue:** `d5_batch/d5_serializer.py` (which matched Lean's `EmitC6_D5.lean` on 180/180 files in `BATCH_REPORT.md:55`) was written by **the builder (Hydrogen)**, not by the independent auditor. In `AUDIT.md` §3–4, the independent auditor (a) re-emitted all 180 CNFs via rebuilt Lean `EmitC6_D5.lean` (matching 180/180 SHA-256 byte-identically and passing DIMACS structural audit in Python), and (b) wrote a truly independent Python encoder `IndepCNF` that intentionally used a *different* encoding (so it is not byte-identical to `cnfD5`). Calling `d5_serializer.py` *"an independent Python serializer"* blurs the distinction between builder-written parity checks and auditor-independent checks.
- **Proposed replacement text (`RESULT_D5.md:65`):**
  > `- All 180 files are byte-identical to the builder's separate Python Lean-spec serializer (d5_batch/d5_serializer.py) and to the auditor's fresh Lean re-emission from rebuilt EmitC6_D5.lean (AUDIT.md §3).`

---

### F8 — LOW: Lean theorem block labeled `"Lean (exact)"` is not verbatim exact

- **Location:** [`RESULT_D5.md:20-28`](file:///workspace/research/STRC6/RESULT_D5.md#L20-L28) vs. [`SoundnessC6_D5.lean:101-111`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean#L101-L111)
- **Exact quote (`RESULT_D5.md:26-27`):**
  ```lean
  (hC_strong : ∀ e₁ (_ : e₁ ∈ C) e₂ (_ : e₂ ∈ C) (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
     G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) : C.card ≤ 15
  ```
- **Issue:** Semantically identical (Lean infers the same types and binder names are unused), but omits the explicit `: Sym2 (Fin N)` type annotations and `_h₁`/`_h₂` binder names from `SoundnessC6_D5.lean:108-109`, omits the `theorem c6free_strong_clique_bound_deg5_mathlib` header line, and reflows lines. Since line 20 says `Lean (exact)`, quoting `SoundnessC6_D5.lean:101-111` verbatim avoids any diff.
- **Proposed replacement text (`RESULT_D5.md:20-28`):**
  ````markdown
  **Lean (exact), `Erdos149.c6free_strong_clique_bound_deg5_mathlib`, SoundnessC6_D5.lean:101–111:**
  ```lean
  theorem c6free_strong_clique_bound_deg5_mathlib
      (hUNSAT : ∀ p ∈ leavesD5List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = false)
      {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (hΔ : G.maxDegree ≤ 5)
      (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
      (C : Finset (Sym2 (Fin N)))
      (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
      (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
        (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
        G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
      C.card ≤ 15
  ```
  ````

---

### F9 — LOW: Inaccurate L149 diff table descriptions for `Reduction6.lean` and `Soundness.lean`

- **Location:** [`RESULT_D5.md:91-92`](file:///workspace/research/STRC6/RESULT_D5.md#L91-L92)
- **Exact quote:**
  > `| Reduction6.lean | 7ef65ab95d9cad45… | f3ee8ad0d1e6b499… | _inv/_base wrappers carrying hereditary C6-freeness; internal Type*→Type |`
  > `| Soundness.lean | 74aa35b67e26fb05… | e58d706700fdcef7… | same as Reduction6 |`
- **Issue:** Directly diffing `/workspace/research/L149/{Reduction6,Soundness}.lean` against `STRC6/l149/` (and matching `VERIFY_B4.md:139-140`) shows:
  - `Reduction6.lean` adds only `_inv` wrappers (`restrict_active6_inv`, `reduction6_from_active_inv`, `strong_clique_reduction6_inv`, carrying a general hereditary/isomorphism-invariant predicate `P`, instantiated with `C6Free` in `ReductionC6.lean`) and narrows `{V : Type*}` → `{V : Type}` on internal helpers; it has **no `_base` wrapper**.
  - `Soundness.lean` adds `_inv` (`sort_reduced_witness_inv`) and `_base` (`sorted_witness_sat_cnfGen_base`, exposing `baseAssign` agreement on `< baseTop w.n'`), and makes **no `Type*` → `Type` change** on any existing declaration.
- **Proposed replacement text:** Incorporated into the replacement table in **F5**.

---

### F10 — LOW: Peak `cake_lpr` RSS conflation and minor TCB/Condition 1 precision

- **Locations:** [`RESULT_D5.md:61`](file:///workspace/research/STRC6/RESULT_D5.md#L61), [`RESULT_D5.md:64`](file:///workspace/research/STRC6/RESULT_D5.md#L64), [`RESULT_D5.md:70`](file:///workspace/research/STRC6/RESULT_D5.md#L70)
- **Exact quotes:**
  - Line 61: `**Condition 1 (wording to use):** *The Lean theorem is conditional on the hypothesis that the 180 CNFs cnfD5 p (p ∈ leavesD5List) are unsatisfiable. That hypothesis is not proved inside Lean. It is backed by CaDiCaL-produced LRAT refutations checked by the CakeML-verified checker cake_lpr, outside Lean.*`
  - Line 64: `- It prints Lean's own cnfD5 (not a re-implementation). DIMACS validity is proved in Lean (cnfD5List_valid).`
  - Line 70: `- The LRAT totals 78.9 MiB (32.2 MiB as .xz). Peak cake_lpr RSS was 936 MB.`
- **Issue:**
  1. Line 70 cites `936 MB` (the builder's `935.90 MB` in `BATCH_REPORT.md:23, 56`) directly beneath *"The auditor re-ran all 180 against its own re-emitted CNFs"*, whereas the auditor's replay recorded **`941.04 MB`** (`AUDIT.md:21, 157`).
  2. Line 61 is clear and faithful to `AUDIT.md` Condition C1, but if quoted standalone as the "wording to use", briefly mentioning Lean `#eval` DIMACS emission (`EmitC6_D5.lean`) makes the italicized sentence cover the full external TCB bridge (`EmitC6_D5.lean` + `cake_lpr`).
  3. Line 64 can note that `EmitC6_D5.lean` calls `cnfD5Gen p 5 16` over `leavesD5_r5 ++ ... ++ leavesD5_r10` (kernel-verified `rfl`-equal to `LeavesD5.leavesD5List` by the auditor, `AUDIT.md:97, 231`), and `cnfD5List_valid` proves literal bounds (`1 ≤ |l| ≤ cnfD5NumVars p`) while zero empty clauses was verified externally (`AUDIT.md:154`).
- **Proposed replacement text:**
  - Line 61: `**Condition 1 (wording to use):** *The Lean theorem is conditional on the hypothesis that the 180 CNFs cnfD5 p (p ∈ leavesD5List) are unsatisfiable. That hypothesis is not proved inside Lean. It is discharged outside Lean by emitting those 180 CNFs via Lean #eval (EmitC6_D5.lean) and checking CaDiCaL-produced binary LRAT refutations with the CakeML/HOL4-verified checker cake_lpr.*`
  - Line 64: `- It calls Lean's own cnfD5Gen p 5 16 (not a re-implementation) over leavesD5_r5 ++ ... ++ leavesD5_r10 (kernel-verified rfl-equal to leavesD5List in AUDIT.md §2.1). Literal-bound validity is proved in Lean (cnfD5List_valid), and 0 empty clauses was verified externally on all 180 emitted CNFs.`
  - Line 70: `- The LRAT totals 78.9 MiB (82,716,740 bytes; 32.2 MiB as .xz). Peak cake_lpr RSS was 936 MB (builder) / 941 MB (auditor replay).`

---

### F11 — LOW: Novelty caveats slightly narrower than `PRIOR_WORK_D5.md` §7

- **Locations:** [`RESULT_D5.md:52`](file:///workspace/research/STRC6/RESULT_D5.md#L52) and [`RESULT_D5.md:54-57`](file:///workspace/research/STRC6/RESULT_D5.md#L54-L57)
- **Exact quotes:**
  - Line 52: `- **Published bounds that give ≤ 15 all need stronger hypotheses, each of which excludes the hairy K5:** C4-free 12; bipartite C6-free 13; {C3,C5,C6,C8}-free 15; girth ≥ 6 gives 9; P6-free 14.`
  - Lines 54–57:
    > - **Caveats:**
    >   - paywalled full texts (notably Lu–Liu–Hu, DAM 2024, and the six from PRIOR_WORK_B4) were not read;
    >   - House of Graphs search requires login and was not used;
    >   - unindexed manuscripts cannot be excluded.
- **Issue:**
  1. `PRIOR_WORK_D5.md` §7 (lines 239–242) also notes two caveats omitted here: (a) the paywalled published *JGT* 2021 CCKP VoR PDF was not directly read (verified via `2003.10139` `.tex`, Crossref, OpenAlex, and DS25 — and likewise the *Indag. Math.* 2020 CvBKP VoR PDF from `RESULT_A`/`VERIFY_A`), and (b) Semantic Scholar hit HTTP 429 rate limits on arXiv-ID lookups (mitigated via OpenAlex, OpenCitations, and arXiv API).
  2. Line 52's list of stronger-hypothesis bounds is illustrative (omitting e.g. `{C3,C5,C6}-free` 13, `{C4,C5,C6}-free` 14, planar girth $\ge 7$ 15 from `PRIOR_WORK_D5.md:20, 167-175`); adding `e.g.` makes that clear.
  3. Optionally note (matching `PRIOR_WORK_D5.md:157` / `PRIOR_WORK_ERRATA.md`) that the twin-extension $G_3^{(1)}$ ties hairy $K_5$ at $15$ as an unverified local observation (so hairy $K_5$ is not claimed to be the *unique* extremal graph).
- **Proposed replacement text:**
  - Line 52: `- **Published bounds that give ≤ 15 all need stronger hypotheses, each of which excludes the hairy K5** (e.g., C4-free 12; bipartite C6-free or {C3,C5,C6}-free 13; P6-free or {C4,C5,C6}-free 14; {C3,C5,C6,C8}-free 15; planar girth ≥ 7 gives χ'_s ≤ 15; girth ≥ 6 gives 9).`
  - Lines 54–57:
    > - **Caveats (from `PRIOR_WORK_D5.md` §7):**
    >   - paywalled journal PDFs (notably Lu–Liu–Hu *DAM* 2024, the six secondary papers from `PRIOR_WORK_B4`, and the typeset *JGT* 2021 CCKP / *Indag. Math.* 2020 CvBKP VoRs, checked via arXiv/HAL instead) were not read;
    >   - House of Graphs search requires login and was not used;
    >   - Semantic Scholar arXiv-ID lookups hit HTTP 429 rate limits (cross-checked via OpenAlex, OpenCitations, and arXiv API);
    >   - unindexed manuscripts cannot be excluded.

---

### F12 — LOW: Minor wording, path-prefix, and archive-metadata nits

- **Locations:** [`RESULT_D5.md:5`](file:///workspace/research/STRC6/RESULT_D5.md#L5), [`RESULT_D5.md:17`](file:///workspace/research/STRC6/RESULT_D5.md#L17), [`RESULT_D5.md:108-111`](file:///workspace/research/STRC6/RESULT_D5.md#L108-L111), [`RESULT_D5.md:117`](file:///workspace/research/STRC6/RESULT_D5.md#L117)
- **Exact quotes & fixes:**
  1. **Line 5:** `Here ω'_2 is the largest set of edges...` → `Here ω'_2 is the size of a largest set of edges...` ($\omega'_2$ is a number, not a set).
  2. **Line 17:** `- a separate networkx brute force here (2026-11-28 10:3x PST) gave...` → Either drop the placeholder `10:3x PST` or cite the saved independent check in this review (`RESULT_D5_REVIEW.md` §2) so no uncited ad-hoc run with a placeholder timestamp remains.
  3. **Lines 108–111:** `manifests/lean_cnf_sha256.txt` (and next 3 rows) omit the `d5_batch/` prefix used on every other `d5_batch/` row in the Hashes table → Prefix with `d5_batch/manifests/...`, and optionally add `d5_batch/archive_tmp_D5BATCH/SOURCE_SHA256.txt` (`fbaadfb5516f0bf0c53507eb48cee1616ef528226b59c46fee1b15032e9d06aa`).
  4. **Line 117:** `plus the p0/p1/p2/reenc logs and results.jsonl (367 files, 67 MB)` → `plus the 6 p0/p1/p2/reenc JSON cache/summary files and results.jsonl (367 archived files listed in SOURCE_SHA256.txt; 369 files including checksum manifests, 67 MB)`.

---

## Final Integrity Check

- `RESULT_D5.md` and all existing files in `/workspace/research/STRC6/` were left completely untouched.
- Only `/workspace/research/STRC6/RESULT_D5_REVIEW.md` and `/workspace/research/STRC6/RESULT_D5_REVIEW.md.sha256` were created.

Verdict: PASS-WITH-CHANGES
