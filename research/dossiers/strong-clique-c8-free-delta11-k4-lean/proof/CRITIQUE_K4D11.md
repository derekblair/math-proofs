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
- **E9.** Wall-2 arithmetic failures at Δ = 11: the 19 '2b' sub-cases have |U| = 7 (→ (7,0)); 'case1' d=2,T=2 is (5,2)
  (→ §8/§9, which do not assume b = 0). |U| = 6 passes.
- **E10 (citation, RESOLVED).** Afzaly–McKay values ex(9,C8)=24, ex(10,C8)=27, ex(11,C8)=31 were confirmed from the live
  page (saved copy checks/external/extremal.html) and the n=9 extremal graph file; no proof depends on them.
