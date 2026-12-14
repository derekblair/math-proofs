# RESULT D5 (STRC6): C6-free graphs with Δ ≤ 5 have strong clique number ≤ 15 (sharp)
v2 (2026-11-28): applies RESULT_D5_REVIEW.md F1, F3–F12; original RESULT_D5.md unchanged (sha256 8173357ddc32eb508f7146e92b429130d9a08b4e787567f606f32303562e148e)
Status: **independently audited, PASS-WITH-CONDITIONS** (STRC6/d5_batch/AUDIT.md, fresh Neon auditor D5AUD, 2026-11-28 ~10:20 PST; zero soundness, formalization or certificate defects found; AUDIT.md sha256 a201d477…1b7c). **Novelty:** the targeted prior-work check (STRC6/PRIOR_WORK_D5.md) found no prior statement. Say "to our knowledge new", with caveats (see Novelty below). Not announced or sent anywhere. Built by Hydrogen (session D5BH, d5_batch/BATCH_REPORT.md sha256 e9cb0d4b…bd46). Prerequisite lemmas were verified separately (d5_lemmas/VERIFY.md: PASS, sha256 ea655187…279c).

## Statement
**Mathematical:** every finite simple graph G with Δ(G) ≤ 5 and no C6 subgraph has ω'_2(G) ≤ 15. Here ω'_2 is the size of a largest set of edges that are pairwise incident or joined by an edge, i.e. pairwise at distance ≤ 2 in L(G).

**Sharpness:** the bound is attained by the **hairy K5**: K5 on {0,2,3,4,5} with one pendant edge at each core vertex (0–1, 2–6, 3–7, 4–8, 5–9). It has 10 vertices and 15 edges.
- **Max degree 5:** core vertices have degree 4+1 = 5, pendant vertices degree 1.
- **C6-free:** a cycle can use only the 5 core vertices, since pendant vertices have degree 1.
- **Strong clique of 15:** all 15 edges are pairwise at L(G)-distance ≤ 2. Core edges meet or are joined by core edges, and each pendant edge touches a core vertex adjacent to every other core vertex. So ω'_2 = 15 = |E|.

**How sharpness was checked:**
- In Lean, unconditionally (no external SAT/LRAT hypothesis, no native_decide, axioms [propext, Classical.choice, Quot.sound]): `Erdos149.hairyK5_sharpness` (SoundnessC6_D5.lean:119, from HairyK5.lean, proved using kernel `decide` plus standard Mathlib/pigeonhole tactics). It states `hairyK5Edges.card = 15`, `hairyK5.maxDegree ≤ 5`, a Mathlib strong clique `STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15`, and no Mathlib `Walk.IsCycle` of length 6.
- Independently, three times:
  - the auditor's from-scratch encoder found the T=15 SAT control and brute-force verified the decoded hairy K5 (|C| = 15, max degree 5, C6-free; AUDIT.md §4.1);
  - the builder's re-encode control `re_ctrl_10_6_T15` recovered the same witness;
  - independently verified by brute force in RESULT_D5_REVIEW.md §2 (exact identity with HairyK5.lean: V=10, E=15, max degree 5, 0 6-cycles over all 151,200 6-permutations, and all 15×15 line-graph distances ≤ 2).
- This graph contains C3, C4 and C5, so it is not excluded by C6-freeness. It is the Δ=5 instance of the conjectured C_{2k}-free extremal family "K_{2k−1} with Δ−(2k−2) pendant edges per vertex" (at k=3, K_5 with Δ−4 pendant edges per vertex).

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
- Uses Mathlib definitions only: maxDegree, Walk.IsCycle, lineGraph.edist. It wraps `c6free_strong_clique_bound_deg5_conditional` (line 32, project-level `MaxDegreeLe`, `StrongAdj` and `C6Free`). The auditor confirmed the conversions and found no redefinitions and no vacuity (AUDIT.md 2(e)).
- Axioms: **[propext, Classical.choice, Quot.sound]**. All 26 exported theorems were re-checked by the auditor's own `#print axioms` after rebuilding all 25 modules from scratch in /tmp. No sorry, admit, native_decide, ofReduceBool, implemented_by, extern or custom axioms.
- The theorem quantifies over SimpleGraph (Fin N) for every N : ℕ, which covers all finite simple graphs up to isomorphism (WLOG, as in RESULT_B4).

**Proof chain inside Lean:**
1. Reduction. `c6free_d5_reduce_and_sort_unordered` from d5_lemmas/ProfileSortD5 and OPathFreeD5, plus the L149 reduction carrying C6-freeness, turns a counterexample (C6-free, Δ ≤ 5, strong clique ≥ 16) into a sorted reduced witness in one of the **59 cells** `casesD5C6`.
   - Those 59 come from the 72 cells of `casesD5`. The proved lemma (e1) `c6free_O_bounds_d5` eliminates 13: (21,8), (22,8), (17..23,9), (18,10), (20,10), (22,10), (24,10) (d5_lemmas/VERIFY.md). The separately UNSAT-certified (18,9) cell (D5_REENCODE.md) is one of those 13, so it is covered by the lemma in Lean and the result does not rely on that earlier run.
   - The witness has a profile in `profiles5` under the proved `swap01` orientation, and the (16,9,(1,3,3)) profile is excluded by the proved lemma `lemma4_bounds_5_16_c6_tight`.
2. Coverage. `leavesD5List_covered` maps every such witness to one of **180 leaves** (r0=5,6 unsplit 7+12; r0=7 split 90; r0=8 split 52; r0=9 split 15; r0=10 r10Light 4).
3. Encoding. `cnfD5_sat_of_sorted` (BridgeD5): the witness satisfies `cnfD5 p`. Every C6 cut clause (2,623 residual cuts in CutsD5_r5..r10, plus the anchor cuts) is **proved sound in Lean** (`c6CutClauseD5_sound`, `filter_validC6Tuple_all`). Cuts are proved, not assumed.
4. So a counterexample makes some leaf CNF satisfiable, which contradicts hUNSAT.

## Novelty (targeted check done: STRC6/PRIOR_WORK_D5.md, fresh Neon D5PW, 2026-11-28 ~10:44 PST, sha256 in PRIOR_WORK_D5.md.sha256)
- **Verdict: no prior statement found.** The checker rates it NEW with high confidence: neither KNOWN nor IMPLIED.
- **Conjecture status:** 15 equals the value given by the conjectured formula $(2k - 1)(\Delta - k + 1) = 5 \cdot 3$ at $k = 3, \Delta = 5$ across all four published formulations: Cames van Batenburg thesis Conj. 4.1.8 ($\Delta \ge \max(4, 2k - 2)$), CvBKP Conj. 7 (no $\Delta$ lower bound in statement; sharp for $\Delta \ge 2k - 2$), CCKP Conj. 5 ($\Delta(G) \ge 1$), and Cranston's DS25 (May 2026 revision, Conj. `\ref{CvBKP-conj}`, $\Delta \ge \max\{4, 2k - 2\}$, still listed open in the literature).
  - Because all four published versions cover $\Delta = 2k - 2$ ($k \ge 3$), the conjecture **as published is false** (`RESULT_A.md` / `RESULT_A_v2.md`: $G_k$ beats the formula by $1$ at $\Delta = 2k - 2$ for every $k \ge 3$; at $k = 3, \Delta = 4$, `RESULT_B4.md` / `RESULT_B4_v2.md` proves $\max \omega'_2 = 11 > 10$).
  - Our result **confirms that the formula $(2k - 1)(\Delta - k + 1)$ holds (and is sharp) at $k = 3, \Delta = 5$** — the first case of the repaired threshold $\Delta \ge 2k - 1$ at $k = 3$ — whereas at $\Delta = 4$ it fails. The repaired conjecture for $\Delta \ge 2k - 1$ remains open for $(k = 3, \Delta \ge 6)$ and all $k \ge 4$.
  - Final external wording for the conjecture framing is for Dee to decide.
- **Sharpness example:** the hairy K5 is already known in the literature as the conjectured extremal graph ("hairy clique H_5" / "of order 2k−1"; G_{t,Δ} in DS25). Its optimality had never been proved, so the new part is the upper bound, not the example. (Uniqueness is not claimed: per PRIOR_WORK_D5.md §3.1 / PRIOR_WORK_ERRATA.md, the twin-extension G_3^(1) also ties at 15 as an unverified local observation.)
- **Best previously proved bounds for all C6-free graphs with Δ ≤ 5:**
  - general: Kumar–Mohar–Pragada 2026 Cor. 1.6 gives 32; Faron–Postle gives 33;
  - C6-free-specific: CCKP Remark 1 gives 35;
  - an unrecorded combination of CCKP Lemma 4.3 with Chvátal–Hanson gives 27.
- **Published bounds that give ≤ 15 all need stronger hypotheses, each of which excludes the hairy K5** (e.g., C4-free 12; bipartite C6-free or {C3,C5,C6}-free 13; P6-free or {C4,C5,C6}-free 14; {C3,C5,C6,C8}-free 15; planar girth ≥ 7 gives χ'_s ≤ 15; girth ≥ 6 gives 9).
- **Δ=4 value 11:** still not found anywhere (update to PRIOR_WORK_B4).
- **Caveats (from `PRIOR_WORK_D5.md` §7):**
  - paywalled journal PDFs (notably Lu–Liu–Hu *DAM* 2024, the six secondary papers from `PRIOR_WORK_B4`, and the typeset *JGT* 2021 CCKP / *Indag. Math.* 2020 CvBKP VoRs, checked via arXiv/HAL instead) were not read;
  - House of Graphs search requires login and was not used;
  - Semantic Scholar arXiv-ID lookups hit HTTP 429 rate limits (cross-checked via OpenAlex, OpenCitations, and arXiv API);
  - unindexed manuscripts cannot be excluded.
- **Wording:** "to our knowledge new (no prior statement found in a targeted search)", not "first".

## Full trusted computing base (must be stated with any unconditional claim)
**Condition 1 (wording to use):** *The Lean theorem is conditional on the hypothesis that the 180 CNFs `cnfD5 p` (p ∈ leavesD5List) are unsatisfiable. That hypothesis is not proved inside Lean. It is discharged outside Lean by emitting those 180 CNFs via Lean #eval (EmitC6_D5.lean) and checking CaDiCaL-produced binary LRAT refutations with the CakeML/HOL4-verified checker cake_lpr.* The unconditional statement therefore trusts:
1. **The Lean 4 v4.33.1 kernel and its axioms** [propext, Classical.choice, Quot.sound].
2. **The Lean `#eval` DIMACS emitter** (EmitC6_D5.lean, sha256 6a1334c3…6a88), which writes `cnfD5 p` to the CNF files.
   - It calls Lean's own `cnfD5Gen p 5 16` (not a re-implementation) over `leavesD5_r5 ++ ... ++ leavesD5_r10` (kernel-verified `rfl`-equal to `leavesD5List` in AUDIT.md §2.1). Literal-bound validity is proved in Lean (`cnfD5List_valid`), and 0 empty clauses was verified externally on all 180 emitted CNFs.
   - All 180 files are byte-identical to the builder's separate Python Lean-spec serializer (d5_batch/d5_serializer.py) and to the auditor's fresh Lean re-emission from rebuilt EmitC6_D5.lean (AUDIT.md §3).
   - The step "the file cake_lpr checked equals the Lean CNF" relies on this emitter and is not proved in Lean.
3. **cake_lpr** (/workspace/tools/cake_lpr/cake_lpr.bin via cake_lpr_safe, CakeML/HOL4-verified LRAT checker; binary sha256 688e465d…6ea9, assembly hash matches cake_lpr.sha256).
   - It returned `s VERIFIED UNSAT` on all 180 binary LRAT refutations from CaDiCaL (`--lrat --binary`, no time limit).
   - **The auditor re-ran all 180** against its own re-emitted CNFs.
   - The LRAT totals 78.9 MiB (82,716,740 bytes; 32.2 MiB as .xz). Peak cake_lpr RSS was 936 MB (builder) / 941 MB (auditor replay).
   - CaDiCaL itself is not trusted: only its proofs are, via cake_lpr.
4. The hardware and OS that ran 1–3.

**Corroboration (outside the TCB):**
- The builder's separate re-encoder (Totalizer + suffix symmetry breaking) gave UNSAT on 180/180 leaves plus 3 mirror spot-checks.
- The auditor's from-scratch encoder `IndepCNF` (no shared code) gave UNSAT on 18 real T=16 leaves (10 hardest, 5 random, 3 band representatives), with 3/3 SAT controls behaving as expected.
- All 10 auditor tamper tests were caught (clause / cut / LRAT bit flips, dropped leaf or band, ≤15→≤14, T 16→15, inserted sorry, invalid 6-tuple).

## Disclosure: L149 reliance (Condition C2)
The proof imports 5 files from our earlier, separately verified L149 development (byte-identical copies in `STRC6/l149/` and `STRC6/v2_B4/l149/`; the auditor rebuilt from `v2_B4/l149/`):
- **All 5 imported L149 files are minimal audited modifications**, identical to those in `RESULT_B4.md` and audited line-by-line in `VERIFY_B4.md` F1.
- Note: `STRC6/l149/CNF6.lean` is an unmodified copy of `/workspace/research/L149/CNF6.lean` (`sha256 1c2a2197…fbc4`, included in `INPUT_HASHES.sha256`), and `CNFC6_D5.lean` adapts its `profileUnitClauses`/`b1ZeroClauses` definitions directly, but `CNF6.lean` is **not imported** by any of the 25 compiled D5 modules.
- The L149 originals in `/workspace/research/L149/` are untouched.

| file | L149 original sha256 | STRC6 copy sha256 | nature |
|---|---|---|---|
| CNF.lean | 4302512c335f89c7… | e7defebb7b452d3e… | targeted Mathlib imports only |
| Lemmas6.lean | 0c7ea84261be1b15… | d849ccce496079da… | targeted Mathlib imports only |
| Reduction.lean | 2fdfd1efd8bfb881… | e29dfb38560b731d… | targeted Mathlib imports only |
| Reduction6.lean | 7ef65ab95d9cad45… | f3ee8ad0d1e6b499… | `_inv` wrappers carrying hereditary predicate `P` (`C6Free`); internal `{V : Type*}`→`{V : Type}` |
| Soundness.lean | 74aa35b67e26fb05… | e58d706700fdcef7… | `_inv` wrapper (`sort_reduced_witness_inv`) and `_base` wrapper (`sorted_witness_sat_cnfGen_base`) |

It also builds on the B4 modules in v2_B4/ (ReductionC6, CasesC6, CNFC6, … hashes in d5_batch/INPUT_HASHES.sha256, 33/33 OK at audit). A writeup must describe the L149 files as "minimal audited modifications of L149".

## Hashes (sha256)
| artifact | sha256 |
|---|---|
| d5_batch/SoundnessC6_D5.lean | 5e337ff6b1a0c9ba17ac6de99c376452fe209bae89ec38a515dea9b9ce77b303 |
| d5_batch/BridgeD5.lean | b1cc1f3d2b6a23c93040847814262f0aa8675a574d68220e18ffb2ed814882b3 |
| d5_batch/CNFC6_D5.lean | 41f987bd4accdd20565f0dbd77067050f1311e4e2acd0c5bec5ac18f06473d3d |
| d5_batch/LeavesD5.lean | b79264a3ce1bca4af65095d43e603c291eec4837a20d438a41344fd575d620b5 |
| d5_batch/HairyK5.lean | 6ecb7681fd30296d1102973183e74982239132589469f9017bf6bf599ba3b1ed |
| d5_batch/EmitC6_D5.lean | 6a1334c33ed6f6f5c1920f794be1a2561e2c7d6addcac5e7cdb4ee8b65ff6a88 |
| d5_batch/CutsD5_r5..r10.lean | 2c439c11…, 3d1bd43f…, 6493cb0c…, fe30025f…, 2ea332df…, dea92f3f… (r5, r6, r7, r8, r9, r10) |
| d5_lemmas/{BoundsD5, OPathFreeD5, ProfileSortD5, Swap01D5}.lean | 2d8d2aea…, db9764cd…, 92d10a7e…, 39fe58b4… |
| d5_batch/INPUT_HASHES.sha256 (33 inputs) | see file |
| d5_batch/manifests/lean_cnf_sha256.txt (180 CNFs) | 3165bf9bdc5f28d7ef74a1396e2001334085d64a9c9feb4927aad70218b49000 |
| d5_batch/manifests/lean_lrat_xz_sha256.txt (180 proofs) | c5fcdcb83b01eefc6141bfb7603f990b8fae068895fd0136e2d2e5b628973959 |
| d5_batch/manifests/lean_cert_manifest.json | 12689e28cbe7738edbd32238f13ff5a32cab9cbc5692b9b2c1a0e2bdb8d36ef9 |
| d5_batch/manifests/reenc_manifest.json | 9273e712c5dc30013394927e2901fc804664726e953b412b03b3fa08b2709d11 |
| d5_batch/archive_tmp_D5BATCH/SOURCE_SHA256.txt | fbaadfb5516f0bf0c53507eb48cee1616ef528226b59c46fee1b15032e9d06aa |
| cake_lpr.bin | 688e465d65451c089fb6509785b4e929e8725d81e3cb1d689b3ec5c600f96ea9 |
| d5_batch/AUDIT.md | a201d477b0b53f76c719513a607345532e550b3f544b4fbf7d1db875b40b1b7c |
| d5_batch/BATCH_REPORT.md | e9cb0d4b4260bd32b535ff60d5a5db19dcedcf055d804181591fdf012e33bd46 |

## Proof archive (Condition C3, addressed 2026-11-28 10:25 PST)
- The 180 CNFs and 180 `.lrat.xz` proofs, plus the 6 p0/p1/p2/reenc JSON cache/summary files and results.jsonl (367 archived files listed in SOURCE_SHA256.txt; 369 files including checksum manifests, 67 MB), were copied to **STRC6/d5_batch/archive_tmp_D5BATCH/**.
- The copy was verified against SOURCE_SHA256.txt (+.sha256) and against the batch manifests (180/180 each). The /tmp/D5BATCH copies are kept.
- With this copy the proofs survive a box refresh. Remaining risk: the whole box volume.

## Reproduce
AUDIT.md §2–3 (rebuild with `lean -j1 -M 3000` in dependency order, re-emit with EmitC6_D5, `xz -dc` each proof, `cake_lpr_safe cnf lrat`). BATCH_REPORT.md lists the scripts run_p0..p3.py.
