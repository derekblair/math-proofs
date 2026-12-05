Native independent verification (fresh executor), not a proof; not Lean; Neon review pending

# VERDICT_K4D9_0AB: independent check of gates 0A and 0B (k = 4, Δ = 9, C8-free strong clique, target |C| ≤ 42)

Verifier: a fresh native executor, 2026-12-03, 08:27–09:26 PST (box replaced ~08:57; lost runs rerun). I wrote all code from the prose definitions
(GATE0A.md, GATE0B.md, PLAN_K4D9_ERRATA.md, census definitions). No code was reused from neon_scripts/, exp01–exp07,
satw or VERIFY0AB.md. Their files were read only to learn data formats and to compare results. The one exception is
the satw *reproduction* (§A.6), which imports exp06/satw.py read-only and is labelled as such.
Everything is under `STRC6/k4d9/indep_0ab/` (src/ = code, run/ = raw outputs, results/ = summaries). It is plain
C and Python (pysat is used only for the satw reproduction), run under prlimit and nice, with memacct checked first.
The box was replaced at about 08:57. Every artefact was checked against the LOG.md checkpoints, the key summaries
were regenerated from the restored data (results/), and the lost runs were relaunched.

## Verdict

- **Gate 0A: PASS.** Cell (7,0): my own enumeration gives exactly the 141 orbits (114/23/4). All 141 close under the
  five rules, and I proved all five on paper. More strongly, **every one of the 29,296,196 (G[U], m, g) vectors of the
  cell at Δ = 9** (all F ≠ ∅, all g = 0..e(G[U])) is closed by the weight-8 filter or one of the five rules. This
  holds even without ext7 or K4P. Δ = 10 calibration reproduced.
- **Gate 0B: PASS.** Cells (2,5)/(1,6): my own enumerator, independent of geng/genc8d7, reproduces the genc8d7 counts
  exactly. U_sc(11) ≤ 26, U_sc(12) ≤ 30 and U_sc(13) ≤ 33 are confirmed directly. The (2,5)[5] closure has 0 open
  cases, the 3 named survivors match, and all multi-component partitions close. The proofs of SC-cut, SCCyc,
  DeltaLe3, QH, Deg9SatEdge and the (1,6) 12v/13v chain were checked on paper. The 1,317-module and 92,907-leaf
  figures were **not** reproduced, because my route uses no tree (errata E4).
- Both verdicts are conditional on the inherited K4D10 framework (the Tutte–Berge cell table, caps, K7C/dense-free,
  HamCert, Dirac). I did not re-verify that framework here (E5).

## A. Gate 0A, cell (7,0)

Setting (re-derived): |U| = 7, H − U is edgeless, W = V \ U, X_x = N^C_W(x), n_x = |X_x| ≤ |N_W(x)| ≤ cap_x = 9 − deg_{G[U]}(x),
|C| = C_in + Σn_x ≥ 43, g = e(G[U]) − C_in, need = 43 − e(G[U]) + g. Every closing rule is C_in-free and monotone in n, so it
suffices to close all m with Σm = need and 0 ≤ m ≤ cap.

### A.1 Paper check of the rules (all SOUND)
- **SL**: for x ≁ y, take A = X_x \ N_W(y) and B = X_y \ N_W(x). They are disjoint, and strong-cliqueness forces A–B
  complete. If |A|, |B| ≥ 3 then x a1 b1 a2 b2 y b3 a3 is a C8. Hence |N_W(x) ∩ N_W(y)| ≥ min(n_x, n_y) − 2.
  **TP**: two subsets of N_W(v) (|N_W(v)| ≤ cap_v). **Connector slack**: greedy in increasing r_i, since r_i ≥ s + i.
- **ext7/w70d** (cycles of K7 with non-edges, plus optionally edges, replaced by distinct connectors, L + nc = 8) and
  **K4P** (3 or 4 non-neighbours; the 4-case is the same cycle with any labelling of the clique) are sound and monotone.
- **K13P**: Σ|R_t| > cap_v gives a collision c0 ∈ R_y ∩ R_z (WLOG, since u0 is adjacent to all three). b ∈ R_z \ {c0} and
  a ∈ R_x \ {b, c0} exist because each |R| ≥ 3. v a x u0 y c0 z b is a C8. ✓
- **P3W**: inclusion–exclusion gives ΣP + 2|T| ≥ Σ|R| − cap ≥ 3. In the cases |T| ≥ 2, |T| = 1 (some P ≠ ∅) and
  |T| = 0 (r0 + r2 > cap and r1 + r2 > cap force P_ij, P_jk ≠ ∅, disjoint), we get distinct c0 ∈ R_i ∩ R_j and
  d0 ∈ R_j ∩ R_k. At most one r is < 4, so the orientation |R_i| ≥ 3, |R_k| ≥ 4 is always available. ✓
- **P5_Pair**: case α (distinct a ∈ R_x, b ∈ R_y; slack 2). Case β (R_x = R_y = {z}): w ≁ x, y and a, b ≁ v, so SC
  forces w ~ a and w ~ b, giving w a x P5 y b (slack 3). ✓
- **P5P4_Pair**: α and β as above (β covers R_x ∪ R_y ⊆ {z}, including the empty case). γ: one R is empty and the
  other has size ≥ 2. SC forces w ~ a, giving v b y P4 x a w (8 vertices, slack 3). ✓
- **P4_Edge**: in α, v1 p a1 P4 a2 q v2. In β, the symmetry group ⟨(v1 a1)(v2 a2), (v1 v2)(a1 a2)⟩ is transitive on
  the 4 vertices, so WLOG m_{a2} ≥ 4. The choices w1, w2, p1, p2 are distinct as argued, and SC gives w1 ~ p1 and
  w2 ~ p2. The cycle uses the edge a1 ~ a2 directly. ✓

### A.2 Independent re-derivation of the 141 orbits (src/a70.c, src/compare141.py)
- I built the 7-vertex isomorphism classes myself (edge addition plus a canonical minimum over 5,040 permutations):
  **1,044** ✓. I enumerated all g = 0..e(G[U]), not just 0..2.
- Δ = 9, w70d-open (g = 0): **791 raw** ✓ (the plan says 791). By g: 791/167/26/2 (g = 0/1/2/3).
- After w70d + ext7 + K4P the open set is **360 raw = 305/50/5 (g = 0/1/2), 0 for g ≥ 3**. That is
  **141 orbits = 114/23/4** in **50/14/4 F-classes**.
- Compared with exp05/orbits141.json under simultaneous relabelling of U (canonical over S7):
  **mine − theirs = 0, theirs − mine = 0, no duplicates.** ✓
- Bonus: over all **29,296,196** vectors, `notW8_notRule = 0`. Every vector is closed by w70d or one of the five
  rules, so ext7/K4P/K4PCap are not needed in (7,0). This extends GATE0A's 234/234 bonus.
- Δ = 10 calibration: 31,024,484 vectors. w70d-open at g = 0 is **13** ✓ (the K4D10 value). One more w70d-open vector
  at g = 1 is closed by ext7/K4P and by the rules. The open orbit after filters is **1** (F_id 1037,
  m = [6,6,8,8,8,3,3]), matching exp05/orbits_d10.json ✓. The rules alone (+ w70d) close all vectors.

### A.3 Two independent rule implementations
C (a70.c) and Python (src/rules70.py, written separately and constructive) give **identical per-rule firing sets on
all 986 w70d-open Δ = 9 vectors (986/986)** and on 14/14 at Δ = 10. Per-orbit rule availability over the 141 orbits:
P5_Pair 120, P5P4_Pair 92, P4_Edge 64, K13P 17, P3W 12 (any firing). Orbits with no rule: 0.

### A.4 Their certificates and tampering (src/certcheck.py)
- results.json: **141/141 Δ = 9 certificates verified, 13/13 Δ = 10**. cap is recomputed from G[U], and the cert's
  cap/R fields are ignored. 84/84 connectors are SL, with P5_Pair connector counts 35/46/19 ✓ (as claimed).
- **Targeted invalidating mutations: 597/597 rejected.** These lower m below a threshold, delete a used G[U] edge,
  add an edge v–x, inflate a connector bound or truncate a path.
- Random mutations: 2,820 total, 1,739 rejected. All 1,081 accepted mutations were confirmed valid by the independent
  finder (0 false accepts).
- Pipeline tamper: altering the orbit data makes compare141 report a mismatch. Removing an edge or vertex in the
  enumerator breaks the 1,044 and 141 counts. The comparison is exact, so any change shows up.

### A.5 Concrete brute-force soundness (src/sound70.py, src/k13p_tight.py, src/mutsound.py)
The test generates random concrete instances (U = 7, W, U–W C-edges, strong clique enforced by adding forced edges,
Δ ≤ D) with m = n or a random m ≤ n. For **every** instantiation of every rule's hypotheses, the paper proof is
executed on the concrete sets and must output a genuine 8-cycle in G. When SL's bound fails concretely, the SL proof
itself must produce the C8. Any failure counts as a ProofGap.
- **Mass totals (15 batches: run/sound_mass.jsonl, 7 batches that survived the box replacement, plus run/sound_mass2.jsonl, 8 rerun batches):**
  - Δ=9: 180,000 instances, 2,108,894 rule instantiations each verified to give a genuine C8, **0 ProofGaps**.
  - Δ=10 calibration: 80,000 instances, 1,383,054 verified C8s, **0 ProofGaps**.
  - Total: 260,000 instances, 3,491,948 verified C8s, 0 gaps.
  - Modes: A (PWW = 0 and 0.97) and C (plain and VENN2) at both Δ.
- All proof branches were exercised: P5 α/β, P5P4 α/β0/β1/γ, P4E α/β, K13P, and P3W |T| ≥ 2, 1 and 0.
- **The harness has teeth (mutation test, results/0A_mutsound.txt).** Unsound weakenings are caught: P5 with slack 0
  (587 gaps), P5 with m_v ≥ 1 (2,865), P4_Edge without max ≥ 4 (3). The weakened K13P (Σ ≥ cap − 1) is *not* caught
  by random instances (0). The tight-instance test k13p_tight (N_W(v) = cap_v, near-disjoint R's) catches it:
  true rules give 0 gaps on 3,000 tight instances (217 K13P fires); the weakened K13P gives **13 gaps** on 3,000
  tight instances (237 fires). See run/k13p_tight_d9.json and results/0A_k13p_tight.json.
- Mode B (local search for C8-free strong-clique instances) found no rule firing on any C8-free state. This is weak
  evidence, since the search reaches max Σn = 22 (Δ=9) / 23 (Δ=10); 511 C8-free states over 30 runs, 0 fires. This is far below need.

### A.6 satw (second method; reproduction, not independent)
- Encoding reviewed. It is a sound relaxation: |X'_x| = m_x C-edges, caps, W-degree ≤ D, U–W strong-clique clauses
  for x ≁ y, SL added as a proved lemma, lex row symmetry (rows freely permutable, inactive rows last), and CEGAR C8
  cuts. C_in constraints are dropped, which is still a relaxation.
- Logs: g = 0 has 113 UNSAT at 120 s and #34 UNSAT in 35.2 s on the 1,200 s rerun. g = 1/2: 27/27 UNSAT.
- My sample rerun (results/0A_satw_repro.jsonl): **9/9 UNSAT** (orbits 32, 45, 79, 88, 94, 101 (g = 0); 134 (g = 1);
  137, 140 (g = 2)), 1.5–50 s each.

## B. Gate 0B, cells (2,5) and (1,6)

### B.1 Independent enumerator (src/genl.c)
genl.c lists all C8-free, Δ ≤ D, 7-set-dense-free (≤ 17) graphs above per-level thresholds. It builds them by adding a
minimum-degree vertex, with t_{n−1} = ⌈t_n(n − 2)/n⌉ (complete, since deleting a minimum-degree vertex of a graph with
e ≥ t_n leaves at least that many edges). Duplicates are removed with my own canonical form (equitable refinement plus
individualisation, with twin pruning).
Sanity: graphs on 4/5/6/7 vertices number 11/34/156/1,044 ✓. Completeness spot-test (networkx VF2, src/upclose.py):
213/213 derived valid graphs were found in the lists.

| count (Δ = 9) | mine | genc8d7 (exp04) |
|---|---:|---:|
| 8v e ≥ 16 | 424 | 424 ✓ |
| 9v e ≥ 19 | 397 (395 conn) | 397 / 395 ✓ |
| 10v e ≥ 22 | 344 (343 conn) | 344 / 343 ✓ |
| 11v e ≥ 25 | 885 (882 conn) | 885 / 882 ✓ |

Max e: 8v 19, 9v 22, 10v 25, 11v 29, 12v 32, 13v 34. These confirm U(8..11) = 19/22/25/29.
Δ = 10 calibration: 9v e ≥ 21: **7** ✓, 10v e ≥ 24: **10** ✓, 11v e ≥ 27: **74** ✓. Of those 74, SC-cut closes
**69** and **5** are not closed (4 at e = 27, 1 at e = 28, all with a degree-10 vertex), an exact match to GATE0B.

### B.2 Paper checks
- **SC-cut** (any disjoint A′, B′ with τ ≥ 2 and the all-pairs j_A + j_B = 8 condition): the 2-matching argument and
  the C8 are sound. The lemma is hereditary and up-closed.
- **SCCyc(9..15)** is also checked by machine: my own complete DPLL (src/sccyc.c) over the strong-clique clauses on C_L
  gives **0 C8-free models for every L = 9..15** (29/9/33/46/78/138/131 nodes). Positive control: L = 6 and 7 yield
  models.
- **No2ConnMinDeg4** (Dirac + SCCyc) ✓. **DeltaLe3** ✓: the disconnected 5+5 and 6+5 cases and the cut-vertex
  (4,4), (5,4), (5,5) and (6,4) cases check out, including the claims "6v with δ ≥ 3 is 2-connected, so it has a
  Hamiltonian C6" and "6v with δ ≥ 4 has all-pairs P4". On my lists, every δ ≥ 4 graph is SC-cut closed: 9v 1,
  10v (e ≥ 21) 11, 11v 117. GATE0B's 1/9/117 ✓.
- **(2,5)-QH**: S = N_G(x) ∩ Q and T = N_G(w) ∩ Q are P7-free, have no P6 between them, and S ∪ T covers H[Q].
  This is a necessary-condition relaxation, so it is sound. **Deg9SatEdge**: S9 vertices have no neighbours outside
  Q, so a C-edge xw leaving U ∪ Q has no distance-≤1 link to h0h1. Sound.
- **(1,6)-A [3,3]**, **(1,6)-C 12v 7+6 / 13v 8+6 / 7+7**, and **(2,5)-A [3,2]**: sound (minor wording slip, E2).
  The 13v case with H − s having three 4-vertex components falls under the 9+5 bound. All partitions of T = 5 and
  T = 6 were rechecked against the ladder.

### B.3 Direct closure on my lists (src/close.c; SC-cut, cycles, QH, Deg9)
- **U_sc(11) ≤ 26**: all **49/49** 11v graphs with e ≥ 27 have an SC-cut witness.
- **(2,5)[5]** (connected Q, 10v/11v, e ≥ 25; the bound uses x0 ≁ x1 (n ≤ 9) or x0 ~ x1 (C_in ≤ 1, n ≤ 8)):
  **884 = 846 SC-cut + 35 QH + 3 Deg9SatEdge, 0 OPEN.**
- The SC-cut + QH survivors are **exactly 3** 11v graphs with e = 25, degree sequences [9,9,8,3^8],
  [9,9,9,4,3^6,1] (= idx 9) and [9,9,9,3^7,2]. Deg9 bounds are 30/30/28 ≤ 42 ✓ (matches the "3 named survivors").
- **Multi-component partitions** (src/unions.py): [3,2] 122 pairs of 7v (connected, e 15–17) + 5v (e 8–10) with sum
  ≥ 25, plus K6+K5, plus [4,1] 9v e = 22 + K3, plus [3,3] 55 pairs of 7v e = 17: **179/179 SC-cut**.
- **(1,6)-C chain, confirmed by computation without using the chain**: 12v e ≥ 31: 91 graphs, all SC-cut
  (U_sc(12) ≤ 30). 13v e ≥ 34: 299 graphs (max e = 34), all SC-cut (U_sc(13) ≤ 33 < 34). The [6] parts of (1,6)
  therefore close.
- Cross-checks: every SC-cut witness was re-verified by an independent pure-Python DFS checker:
  **2,432 + 179 + 390 valid, 0 invalid**. Single-vertex perturbations are mostly rejected (3,738/4,864 etc.).
  QH/Deg9 data was re-derived in Python for all 38 non-SC-cut graphs: 38/38 agree.
- Tampering (run/tamper): marking one 11v e ≥ 27 graph as non-SC-cut → the U_sc claim fails (1 not closed). Disabling
  QH → 8 OPEN. Disabling Deg9 → 3 OPEN. Adding random edges to 11v graphs → c8 = 1 is detected where it applies.
  The checker reports bad data as open, never as closed.

## Errata (none blocking)
- **E1 (MINOR, docs, 0B).** GATE0B's SC-cut counts (9v: 13 killed / 384 viable; 10v: 203 killed / 141 viable) come
  from gate0b.py's *restricted* witness search (disconnected, cut-vertex and 2-core splits), not from the lemma as
  stated. The general lemma kills 131/397 at 9v (e ≥ 19) and 253/344 at 10v (e ≥ 22). This does not affect soundness,
  but the text should say "restricted search".
- **E2 (MINOR, wording, 0B (1,6)-C 7+6).** "≤ 1 missing edge kills ≤ 2 of the 6 orderings" is wrong when the missing
  edge lies inside the middle triple: it kills 4 of 6. The conclusion still holds, because 4 < 6 leaves a Hamilton P5.
- **E3 (MINOR, wording, 0A §1).** r(x,y) includes c(x,y), which is only defined for x ≁ y. Read it as c = 0 on
  G[U]-edges. No effect, since 0 TP connectors are used.
- **E4 (INFO, scope).** The 1,317-module / 92,907-leaf tree size and the Mode A/B module counts were not
  independently reproduced, because my route is direct enumeration. The gate's mathematical content (0 open) is
  reproduced; the budget numbers rest on the native rerun only.
- **E5 (INFO, scope).** Both gates inherit K4D10 facts that I did not re-verify: the Tutte–Berge cell table and caps,
  K7C (dense-free, ≤ 17), HamCert, KGLow Dirac, and the ladder values beyond what B.1 confirms.
- **E6 (INFO).** U(13) is 34 in the enumeration (the ladder bound is 35), and U(12) = 32 equals the ladder. Only for
  information.
- **E7 (INFO, testing).** Random concrete testing alone missed an unsound K13P weakening; a tight targeted generator
  was needed (A.5). Any future soundness harness for cap-based rules should include tight instances.

Nothing was pushed, merged or posted. Nobody else's files were edited, and no tmux sessions were touched.
