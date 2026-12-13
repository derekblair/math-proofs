# CRITIQUE_K4D12: self-critique of PROOF_K4D12 / PLAN_K4D12

**Label: native, Neon review pending.** This is a self-critique by the same coordinating session that wrote the plan, so it
is **not independent**. A fresh Neon critique is due after the agy quota reset (~Dec 2, 11 PM PST).

**Verdict: MATH COMPLETE MODULO TWO COMPUTER-CHECKED FINITE LEMMAS; LEAN BUILD BLOCKED (C1).**

## Findings
- **C1 (BLOCKING for the Lean build): Lemma 7A has no hand proof.**
  - Cell (|U|, T) = (4, 3) at Δ = 12 needs |C| ≤ 63. The naive bound is 48 + e₀ with e₀ ≤ 21.
  - The #237 tool (HamConn7: 7-vertex graphs with ≥ 19 edges are Hamilton-connected) covers e(G[K₀]) ≥ 19. Ore's bound gives
    ≥ 18; both are verified exhaustively.
  - At 16–17 edges, 1,932 labeled 7-vertex graphs are not Hamilton-connected: 1,827 with 16 edges and 105 with 17.
    Hamilton-connectedness alone therefore cannot close the cell.
  - PROOF §3 closes the cell with Lemma 7A (6-vertex paths between all pairs, and no 4 pairwise non-Hamilton-connected
    vertices, with the K₆ + pendant exception). This was checked by two independent exhaustive programs
    (`checks/lemma7a.py` over complements, `checks/lemma7a_dp.py` with bitmask DP over all 2²¹ edge sets).
  - **Why it cannot be built now:**
    - No uniform argument is known. HamAvg averaging leaves up to 1.5 expected missing edges, so the #237 HamConn7
      technique does not transfer.
    - A kernel `decide` over 27,896 graphs is excluded by policy (no `decide` over graphs) and is not realistic under the
      1000 MiB cap.
    - A hand formalization means a case analysis over the structure of a ≤ 5-edge complement on 7 vertices, plus explicit
      path constructions over an abstract 7-element `Finset`. I estimate 800–1,500 Lean lines with no paper proof yet to
      follow.
- **C2 (MAJOR): Lemma 4.1 (5-vertex star classification) is computer-checked only.** A hand proof is short:
  - F has 4 edges on 5 vertices and no all-F 4-cycle.
  - If its maximum degree is ≤ 3, an explicit 5-cycle with exactly 3 F-edges exists, by cases on the degree sequence.
  - It still has to be written before it can be formalized.
- **C3 (MAJOR): W2-a needs a new accounting lemma.** `KGLow.no3T_master_ineq` folds C_in ≤ e(G[U]) into the bound and
  loses equality, but W2-a needs "|C| ≥ 64 ⇒ all Q-edges in C". Fix (E3): a separate `C_in`-explicit decomposition from
  `KGen.UnifiedAccounting` pieces.
- **C4 (MAJOR): O1 depends on 2-connectivity.** `dirac_two_connected_cycle` needs `IsTwoConnected`, and the min-degree-4,
  8-vertex ⇒ 2-connected step has to be proved. The paper argument is sound: components of a 7-vertex graph with minimum
  degree ≥ 3 have ≥ 4 vertices.
- **C5 (MINOR, scope):** cell (2, 5) is tight at 63 (24 + h(5) = 39), so stability and uniqueness at Δ = 12 are out of scope.
- **C6 (MINOR):** in Prop. 3.1 the pendant case uses H₀ = J, which needs e₀ = e(J) = 16. That holds because
  16 ≤ e₀ ≤ e(J) = 16.
- **C7 (checked):** (F1) uses `lineGraph.edist ≤ 2` ⇔ the two edges share a vertex or are joined by a G-edge, as in #237
  T3/Dense7. (F3)'s cycle has exactly 8 distinct vertices (y, z and 6 vertices of K₀). The W2-a cycle was checked vertex by
  vertex.
- **C8 (checked):** the Wall-2 arithmetic was re-run (`checks/wall2_arith_d12.py`). Exactly two equality sub-cases fail
  (W2-a, W2-b), and both are handled in §4.

## Binding errata
- **E1:** No Lean work on K4D12 until C1 is resolved by a written hand proof of Lemma 7A (or the coordinator or Dee changes
  the policy).
- **E2:** Lemma 4.1 gets a written hand proof before `K4D12.Star5` is started.
- **E3:** W2-a uses a new C_in-explicit accounting lemma; `no3T_master_ineq` is used only for e(F) ≥ 4 and Σ slackE = 0.
- **E4:** The O1 module proves `IsTwoConnected` for 8-vertex graphs with minimum degree ≥ 4 and then applies
  `dirac_two_connected_cycle` with s = 4.
- **E5:** The headline is exactly the PLAN statement (Δ ≥ 12, bound 7(Δ − 3)). For Δ ≥ 13 it delegates to #237. No
  stability or uniqueness claims.
- **E6:** All gates are unchanged: memacct.py effective_free ≥ 0 before every Lean start, the v3 runner, the 1000 MiB
  per-module cap, standard axioms, no `sorry`, `admit` or `native_decide`, and no `decide` over graphs.

## Resolution (native, 2026-11-30 ~19:00 PST; Neon review pending)
- **C1 / E1:** resolved. Hand proof of Lemma 7A written in `PROOF_K4D12.md` §3A (HC5, HC6+ with proof, Shortcuts A/B/C,
  residual tables R1–R7, E, A1–A4); `checks/lemma7a_hand.py` confirms every labeled case is covered (the exhaustiveness of the residual list is this computer
  check, not a hand proof; Neon #244 MINOR-1). The hand proof was
  designed and cross-checked before any Lean work (LOG 18:20). GO decision: coordinator 17:42, under Dee's standing ask.
- **E2:** the Lemma 4.1 hand proof (§4A, `checks/star5_hand.py`) was **written after** `K4D12.Star5` was generated and
  compiled (the classification had been machine-checked by `checks/star5_classification.py` before). Deviation noted.
- **E3–E6:** followed. W2-a uses direct accounting in `W2Special.w2a_refute`; O1 is `Ex9_27` via Dirac on 8 vertices;
  headline exactly as PLAN; gates unchanged (memacct ≥ 0, v3 runner, peak 913.8 MiB PassMax (VmHWM 911.2, audit/BUILD_PROGRESS.md; Neon #244 MINOR-4), standard axioms only).
- **Lean structure note:** Lemma 7A and Lemma 4.1 in Lean split on adjacency bits (generated `by_cases` trees, every leaf
  closed by an explicit path/cycle or a counting contradiction), not on iso classes as in the paper proof.

## Neon peer review of PR #244 (audit/NEON_REVIEW_244.md, Gemini 4 Neon xhigh, 2026-12-03 01:46 PST): errata and status
Verdict ACCEPT: 0 BLOCKING, 0 MAJOR, 6 MINOR. Statements, the 36-cell matrix at Δ = 12, Wall-2 arithmetic, no hidden Δ ≥ 13 use,
small-graph facts (exhaustive n = 8, Star5, Lemma 7A), hygiene (3,783 decide uses, none over graphs), 35/35 build = replay olean
parity and generator regeneration all PASS. Errata (N = Neon), native follow-up 2026-12-03 (docs/scripts only; no Lean source or
olean changed):
- N1 (MINOR-1) §3A: exhaustiveness of the residual list is the computer check checks/lemma7a_hand.py, not a hand proof. -> FIXED
  wording (PROOF §6, this file C1/E1); Lean proves Lemma 7A unconditionally and does not use §3A.
- N2 (MINOR-2) stale "[computer-checked] / no hand proofs yet" text in PROOF lines 4-5, 21. -> FIXED.
- N3 (MINOR-3) (3, 4) is also at 63 in the table (slack 3 with ex(9, C8) = 24); (5, 0), (5, 1) meet the naive bound. -> FIXED (notes).
- N4 (MINOR-4) BUILD_PROGRESS header said K4D13; peak quoted as 913.6 vs PassMax 913.8 (VmHWM 911.2). -> FIXED (header, PLAN,
  this file, BUILD_REPORT).
- N5 (MINOR-5) replay.sh compared nothing at the end; /tmp/K4D13 hardcoded. -> FIXED: sorted diff against both committed
  manifests (audit/OLEAN_HASHES_{build,replay}.sha256; equal as sets); UPSTREAM_K4D13 overrides the #237 olean dirs in replay.sh and
  verify_upstream.py.
- N6 (MINOR-6) compile_k4d12.py --verify-upstream-parity covers only KGen + KGLow; stray __pycache__; copied local names in
  Wall1_D12. -> DOCUMENTED (verify_upstream.py, run first by replay.sh, checks all 72); no __pycache__ is committed in this dossier;
  the local names are left so the oleans stay byte-identical.
