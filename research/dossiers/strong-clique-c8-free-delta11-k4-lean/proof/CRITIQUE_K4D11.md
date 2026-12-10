# CRITIQUE_K4D11 — self-critique with binding errata (native, Neon review pending)
Revision 3 (2026-11-30 ~20:50 PST). Written by the same native coordinator as PROOF/PLAN; not independent.

## Verdict: Lean build **GO** (all cells have proofs; E4, E5, E7 are build-time obligations). No PR until Main_D11 builds.

## Binding errata
- **E1 (RESOLVED in rev 2).** Cell (5,2) with a 5-vertex Q carrying 8–10 C-edges: closed by hand (PROOF §9, Lemma Q +
  closure), checked by q52_reduce.py and by the independent SAT relaxation qsat.py (all UNSAT). Neon must re-check the
  soundness of the SAT relaxation (pool of W-representatives; m = 2 per U-vertex; pool size 5m) and the hand case split.
- **E2 (RESOLVED in rev 3, by route (b)).** Lemma W70 is proved by an explicit-witness case analysis (PROOF §3 Part 3):
  decision trees over the 21 non-edge indicators for each p = #{n ≥ 6} ∈ {2..7}, 192 infeasible leaves (★w) and 5,967
  explicit weight-8 cycles with a fixed SDR order valid on the whole n-region of the leaf; p ≤ 1 by arithmetic.
  The rev-2 worry ("by_cases tree unbounded") was wrong: with the weak abstraction (★w) and P/X-internal pairs split
  first, the trees have 6,159 leaves. Formalised: K4D11.W70P*_* (76 modules, max VmHWM 965 MiB), W70Abs, W70Graph
  (`w70_refute`, axioms propext/Classical.choice/Quot.sound). Coverage re-derived by checks/w70tree_verify.py.
  Neon must re-check: the abstraction (only h1, h2, sortedness, b ∈ {0,1} are used — sound by construction since the
  Lean statement takes exactly these), and that the leaf count of the Lean modules matches the trees (script).
- **E3 (RESOLVED in rev 2).** Lemma W5 (e_out ≤ 7) now has a 3-line hand proof via the existing staircase route (PROOF §8).
- **E4.** PROOF §6: K4D12 `cell43_bound` cannot be reused verbatim at Δ = 11; must split pendant / non-pendant.
- **E5.** PROOF §7 P3* refutation and the §0 detour extension are new native arguments (detour for a G-edge uses
  inclusion–exclusion inside N^ext(w) and needs S = 0). Neon must re-check.
- **E6 (RESOLVED in rev 2).** Lemma B is written in full (PROOF §4) with HC7-3 (new, via HC6+) and the 8-vertex lemma;
  HC7-3 verified on all labeled M (checks/hc73.py). Remaining dependency: Lemma 7A (P6, AH) and HC6+ from K4D12 §3A.
- **E7.** PROOF §5 (2,5): the Lean form needs a separation/cut-vertex counting lemma not in KGLow.
- **E8.** w5.py / w70.py enumerate only minimal-sum n-vectors; valid by monotonicity of the SDR condition in n.
- **E9.** Wall-2 arithmetic failures at Δ = 11: the 19 failures (18 '2b' sub-cases with |U| = 7 (→ (7,0)); plus 'case1' d=2,T=2, which is (5,2)
  (→ §8/§9, which do not assume b = 0). |U| = 6 passes.
- **E10 (citation, RESOLVED).** Afzaly–McKay values ex(9,C8)=24, ex(10,C8)=27, ex(11,C8)=31 were confirmed from the live
  page (saved copy checks/external/extremal.html) and the n=9 extremal graph file; no proof depends on them.

## Neon peer review of PR #265 (audit/NEON_REVIEW_265.md, Gemini 4 Neon xhigh, 2026-12-03 00:33 PST): errata and status
Verdict ACCEPT-AFTER-FIXES, 0 BLOCKING: statement fidelity, the recomputed (|U|, T) cell matrix at Δ = 11, no hidden Δ ≥ 12 use,
generated-tree replay (6,159 W70 leaves, HC7/QFin/Cell43S) and source hygiene all PASS. The review read the working directory
STRC6/k4d11, not this dossier, so some "missing artifact" points are already answered here. Findings (N = Neon), native follow-up:
- N1 (MAJOR-1) BUILD_PROGRESS shows Main_D11/Sanity_D11 built before the 11:01 linter-only edits; no committed build manifest or
  V1-V6 outputs. -> ANSWERED: V1 (audit/VERIFY_NATIVE.md) reran the cold replay from scratch after those edits, 105/105 oleans
  byte-identical to the build (audit/OLEAN_HASHES_{build,replay}.sha256), and V2-V6 outputs are committed (lean/axioms.out,
  audit/hygiene.out, audit/types.out, audit/tamper_results.json, audit/vmhwm_dossier_replay.tsv; peak 957.0 MiB).
- N2 (MAJOR-2) replay.sh had no parity/audit step; replay_k4d11.py: wrong audit filename, /proc match failed for `--lean lean`, no
  cap. -> FIXED: replay.sh diffs against audit/OLEAN_HASHES_build.sha256; replay_k4d11.py names audit/AuditAxioms.lean, matches the
  lean binary by basename, fails on an unmeasured (0 MiB) module and on VmHWM > --max-vmhwm-mib (default 1000, olean removed).
  The 50 ms /proc polling is kept (as in every build here; the runner also records peak anon).
- N3 (MINOR-1) hygiene.sh missed `public axiom`/opaque/partial/ofReduceNat/csimp and counted decide lines. -> FIXED (still PASS:
  105 files, 0 hits; 6,755 decide occurrences, all on concrete data).
- N4 (MINOR-2) docs: PROOF §6 pendant "16 + 40 = 56" is 16 + 28 + 11 = 55 ≤ 56; "19 '2b'" is 18 '2b' + 1 case1 = 19
  (checks/wall2_arith_d11.py); Staircase_Realize_Low is K4D12.stair_contra in Lean; stale status notes; BUILD_PROGRESS header said
  K4D13; CHECKS.sha256 lacked the 8 w70tree files; tamper.py docstring. -> FIXED (docs/hashes only). The stale comment and local
  name in CellGen.lean are left unchanged so the shipped oleans stay byte-identical. Also removed the committed
  lean/__pycache__/*.pyc.
