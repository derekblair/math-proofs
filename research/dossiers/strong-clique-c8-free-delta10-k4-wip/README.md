# WORK IN PROGRESS — C8-free strong clique, k = 4, Δ = 10 (target bound 7(Δ−3) = 49)

**Status (2026-12-02 PM): the full Δ = 10 bound is proved in Lean, unconditionally: K4D10Z.Thm `c8free_strongClique_le_d10`
(+ `…_maxDegree_d10`, `…_fin_d10`), axioms [propext, Classical.choice, Quot.sound]. Independent check: indep_rest/VERDICT7.md PASS
(math + clean rebuild); its build-script errata are fixed (LEAN_PLAN rev 22). Native, Neon review: NEON_REVIEW_269.md
(ACCEPT-AFTER-FIXES, 0 blocking; errata in CRITIQUE_K4D10.md). **Scratch rebuild PASS (2026-12-03 03:05 PST, native):** lean/rebuild_scratch.sh from empty olean dirs, ALL_DONE exit 0; 36,910/36,910 artifacts byte-identical to the shipped tree (after refreshing 18 stale pre-split K4D10X oleans); final axioms standard; this closes VERDICT7's reproducibility point and Neon N1 (LEAN_PLAN rev 23). Sections below dated earlier are historical where they say "not yet".** Stacked on #265 (Δ = 11). Draft; never merge.

## Independent audit (fresh agents, from the PROOF text only; own code)
H = hand re-derived, C = independently computed. Sources: indep43/SOUNDNESS.md, indep_st/VERDICT.md, indep_rest/VERDICT{,2,3,4}.md.

| Step (PROOF §) | Audit | Where |
|---|---|---|
| Framework: Tutte–Berge barrier U, \|U\|+T ≤ 7, counting, caps | H | VERDICT row 1 |
| ν(H) ≤ 7 | C (SAT) | VERDICT 1b |
| Cell list (13 cells) | H + C | VERDICT 2, cells.py |
| ex(8,9,10; C8) = 22, 24, 27 | C | VERDICT 2b |
| Lemma K7C (§A) | H + C (paths 0 failures; SAT at Δ = 7), **and Lean** | VERDICT 3 |
| SL, K4P, K4P′ (§B, §M) | H + C (4,300 real graphs), **and Lean** | VERDICT 4 |
| (4,2), (5,0), (3,3) (§C) | H | VERDICT 5 |
| (3,4)[2,2] (§C) | H | VERDICT2 |
| (2,5) thresholds, K6·K6 (§D) | H + C | VERDICT 6, indep_st |
| (7,0): 13 open vectors, 5 hand classes (§M) | C (w70.c) + H; class lemmas **Lean** | VERDICT 7, 8 |
| (6,0), (6,1) bad 2 → K4P | C + H | VERDICT2 |
| (5,0), (5,1), (5,2) e_out ≤ 7 (w5_d10 bad 8 → K4P, §Q) | C + H | VERDICT2, indep43 |
| (5,2) e_out 8–10: Lemma Q + Δ = 10 cell closure (§V) | H + C (residual 0); Lemma Q **Lean** | VERDICT3 |
| (4,3) e_out ≤ 11 (wud) | C | VERDICT2 |
| (4,3) QH: 1,237 closures, Mreq | C (exact match) | VERDICT2 |
| (4,3) ext43, STAR, gen43 R1–R5 (§N–§P) | C (all 233 jobs) | indep43 |
| (3,4) QH 78 closures, Hub′, §T | C + H | VERDICT2, indep_st |
| §S ladder, CH(9..13), (1,6), (0,7), (2,5) | H + C, **and Lean** | indep_st |
| (4,3) check43_sound (Hyp faithful, tamper tests, regeneration) | H + C + Lean re-run | indep_rest/VERDICT4 (PASS) |
| (4,3) `cell43_d10` end to end (clean rebuild of 1,163 bridge modules, byte-identical regeneration, tamper tests, axioms) | Lean re-run + C | indep_rest/VERDICT5 (PASS, 2026-12-02) |
| §U Q-list completeness | H (trivial: all 365 connected 6/7-vertex graphs, 12–17 edges) | VERDICT2 |

Errata found by the audits and fixed: CRITIQUE E28 (R3 needs t ≠ t′), E31.5 (§T endpoint wording), E36 (§M class 5 / class 1
text), E38 (Lemma Q restated, (6,1) G[U], labelled-vector counts, 1,470 = 1,438 + 32), E39 (Δ = 10 cell closure for Lemma Q;
stale q52_reduce_d10.out regenerated). No soundness gaps were found.

**§D cell status in Lean (2026-12-02 07:05 PST, native, Neon review pending).** The frame `K4D10F.MainC.le49_of_cells` reduces the
bound to `OpenCells` (cells 25, 34, 42, 50, 51, 52, 60, 61, 70); all other cells are closed in the frame.

| cell (u,t) | Lean module / theorem | status |
|---|---|---|
| (0,7), (1,6), (3,3), others | K4D10F frame | compiled |
| (2,5) | Cell25 | compiled |
| (3,4) | K4D10Y.Cell34 `cell34_of_big` + K4D10Y.Q8 `big34_of_9` (8-vertex Q via the HamCert certificate, K4D10Y.H8, 690 modules) | compiled (Q8 892 MiB); **Big34_9** (one 9-vertex exterior component) now compiled: K4D10Z.big34_9_holds (big9/README.md) |
| (4,2), (5,0) | Small | compiled |
| (4,3) | Cell43 `cell43_d10` | compiled |
| (5,1) | Cell51 | compiled |
| (5,2) | K4D10V.Graph `cell52` | compiled (970 MiB) |
| (6,0), (6,1) | K4D10X.Graph `cell6` | compiled (904 MiB) |
| (7,0) | K4D10W.Graph `cell70` | compiled (896 MiB) |

K4D10Y.Main `le49_of_big9 (h9 : Big34_9 G C hC) : C.card ≤ 49` and K4D10Y.Thm (`c8free_strongClique_le_d10_of_big9`, `…_maxDegree_d10_of_big9`, `…_fin_d10_of_big9`, K4D11.Main_D11 shape; axioms [propext, Classical.choice, Quot.sound]) give the full Δ=10 bound conditional on Big34_9. **Unconditional (2026-12-02 09:55 PST): K4D10Z.Thm `c8free_strongClique_le_d10`, `…_maxDegree_d10`, `…_fin_d10`, axioms [propext, Classical.choice, Quot.sound]**, with Big34_9 discharged by K4D10Z.big34_9_holds (kernel-checked certificate, 395 modules + Mathlib bridge; memory lean/notes/k4d10z_hwm_1202.txt, all ≤ 903 MiB). Native, Neon review pending. **Memory (VERDICT6 E1 fix, 2026-12-02 07:50 PST):** the earlier Main/Thm imported every cell module publicly and measured 1017–1036 MiB (file-backed olean mappings of ~6,950 modules; the 985/991 figures in the previous revision did not reproduce). Main now imports the cells through thin interfaces K4D10Y.I.{Frame,C25,C34,C42,C51,C52,C6,C70}, each importing its cell module privately, plus K4D10Y.Stmt (Big34_9 and `Cell`, which only imports K4D10F.Frame). Measured with run_low_lean_candidate_v3.sh (lean/notes/assembly_hwm_1202.txt): Main 826, Thm 836, interfaces 822–949 (I.C42 949, I.Frame 935), Q8 883 MiB. `#print axioms` still traverses privately imported proofs (checked with a scratch sorry test). Rebuild: lean/rebuild_asm.sh (called by lean/rebuild_all.sh; assembly_modules.txt, 1,475 modules), then the K4D10Z section. (Big34_9, earlier described here as open, is discharged by K4D10Z.big34_9_holds.)

**Reproducibility (VERDICT7 errata, 2026-12-02 PM; native, Neon review pending):** indep_rest/VERDICT7.md passed the math and the clean rebuild (36,894/36,895 byte-identical) and listed build-script errata E1–E10; all are fixed (LEAN_PLAN rev 22). `lean/rebuild_all.sh` now runs unattended from empty olean dirs (regenerates the K4D10G/V sources, builds the extra KGLow modules, enforces the 1000 MiB cap, RESUME=1 restartable); `lean/rebuild_scratch.sh SCRATCH` runs it on a `git archive` copy of this dossier in a private mount namespace. K4D10X.T98/T91 are split (T98p/T91p), max 894 MiB.

## Lean (lean/, standard axioms only: propext, Classical.choice, Quot.sound; no sorry/admit/native_decide)
- K4D10S.ChordSound: certificate checker with a soundness proof; K4D10S.CH.*: CH(9..13) certificates (116 modules).
- K4D10M (Mathlib): Bridge, CHM (`chM`), D2C/DW (`d2c`, `d2cW`, Dirac via the Woodall dossier), LadA/Ladder/LadE/LadU
  (`lad_edges`, `cor13_edges` (1,6), `cor1415_edges` (0,7), `k6k6` (2,5)), SL (`sl`), K4P (`k4p`, `k4p'`), Classes (`sl_or`,
  `k4sl`, `k4psl'`), LQPath (`lq_p3`, `lq_p4`, `lq_ham`) and LemmaQ (`cover3`, `lemmaQ`: **Lemma Q is fully formal**).
  Class15 (`class5`, `class1`): with Classes, all five §M class lemmas are formal. K7Path/K7C/K7Count (`k7_ham` HC7-3, `k7c`: **Lemma K7C is fully formal**).
  Axioms.lean prints all 32.
- K4D10G (prototype): certificate checker for the (4,3) gen43 labelling search with a proved soundness theorem (`chk_sound`);
  three vectors (including the largest, 20,739 nodes) have kernel-checked `check43 … = false`. The graph-level soundness of
  check43 is not yet Lean. [historical: check43_sound is now proved, see below]
- K4D10S.PathCert: a second small certificate checker (path facts on graphs on n vertices with ≤ k non-edges), with a proved
  soundness theorem `pchk_top`; K4D10S.LQ.M0–M59 are kernel checks (`decide +kernel`) on concrete certificate trees for the
  Lemma Q path facts (P3, P4, H over all 3-subsets), generated by pathcert/genq.py and dispatched by LQD (pathcert/gendisp.py).
  No `decide` over graphs anywhere.
- Build: `lean/rebuild_all.sh` (Woodall oleans from the persistent copy lean/kglow_src via lean/kglow_rebuild.sh, then
  ChordSound, the CH certificates, PathCert and the LQ certificates, then K4D10M). Every module is under 1,000 MiB peak memory.
- [historical, rev 14] Not yet Lean then: the cell-level counting and the computational closures (§M vectors, wud, QH, ext43/STAR/
  gen43, §T). All are Lean now (K4D10F/G/V/W/X/Y/Z); see LEAN_PLAN_K4D10.md rev 19-22.

Lean build prerequisites (Neon #269 N7): Lean v4.33.1 (elan) and the prebuilt Mathlib listed in lean/notes/mlp.txt; the 19 KGen
oleans in /tmp/KGEN/olean built from STRC6/kgen/src; the memacct gate (/workspace/research/sched/memacct.py) and the runner
run_low_lean_candidate_v3.sh. Paths are absolute (/workspace/research/STRC6/k4d10, /tmp/K4D10); to rebuild a copy without touching
them, use lean/rebuild_scratch.sh SCRATCH (bind-mounts the copy and empty olean dirs in a private mount namespace).

Requirements for the computations: Python 3 with networkx (ortools 9.15 for the CP-SAT cross-checks), nauty 2.8.9 geng for
the legacy exterior lists (now superseded by §S/§T), a C compiler for lists/*.c.

**check43 soundness (2026-12-01 late, native, Neon review pending):** `K4D10G.check43_sound` proves the gen43 labelling checker sound for Mathlib graphs (standard axioms). With per-vector certificates (`check43 … = false`), each (4,3) vector admits no configuration. See PROOF §P Lean note and LEAN_PLAN rev 16.

## Lean bridge for the (4,3) cell (rev 17, 2026-12-02 ~00:30 PST; native, Neon review pending; historical heading: the full theorem is now unconditional, K4D10Z.Thm)
Statements (K4D10G, all rc=0, standard axioms):
- `HypU G C uu F m` (World): sc : SC G C; free : ¬ cycleGraph 8 ⊑ G; deg : ∀ v, G.degree v ≤ 10; uinj; gU : G.Adj (uu x) (uu y) ↔
  isF F x y = false (x ≠ y < 4); Fdeg (literal check); nbig : m_x ≤ |N^C(uu x) \ U|.
- `closesU_sound : HypU G C uu F m → closesU F m = true → False` (UCyc; ext43 U-only 4-connector rule).
- `qhCert q cq pw Lf A` and `qh_bound : Hyp G C uu e q cq F m → qhCert q cq pw Lf A = true → ∀ u < 4, m_u ≤ A` (QH; Lemma QH).
- `HypJ G C uu e q cq F need` (Box) = Hyp without m, plus big : need ≤ Σ_{x<4} |N^C(uu x) \ U|.
  `job_qh`, `job_bad`: from `classOK F need R = true` (every box vector closesU or in R) and a refutation of R.
- Jobs/J0–J36: `job<i> : HypJ G C uu e q cq F need → False` for all 1,470 (Q, F), need = 44 + |F| − |cq|.
- QTree: `qt_sound` (Q-list completeness tree checker over 21-bit masks). QT/E13–E17 (820 modules, generated by
  qlist/tree/q43tree.c + emit_qtree.py): `root : PQ E cores survs 0 0` — every 21-bit mask with E bits and nonincreasing
  degrees contains a listed QH core or is a listed survivor. All compiled rc=0 (01:00 PST).
- QGlue/QHSplit/Cell (gen_cell7.py): `E<E>F<r>.q7 : HypJ G C uu e 7 cq F_r need → popc 21 (qmOf C e) = E →
  (∀ a < 7, ∃ b < 7, C.Adj (e a) (e b)) → False` for the 28 (E, r) with nonempty residual (sorted relabelling WLOG,
  core certificates `qhCert` split into chunk theorems via `qhCert_intro`, survivors relabelled onto list entries).
- Q6 + Cell/Q6E* (gen_cell6.py): the same for 6-vertex Q (`go6` exhaustive count-pruned enumeration, `q6`).
- **Cell43 (B5)**, Mathlib + KGen (lean/cK.sh adds the KGen oleans):
  - `Comp.comp_shape`: compHalfSum (edgeInducedGraph G C hC) U = 3 and ≥ 13 edges of C avoiding U ⇒ |Wset C U| ≤ 7
    (Wset = non-isolated vertices of H − U) or H − U = K5 + K3 (+ isolated) with exactly 13 edges.
  - `Setup`/`Pat`/`Count`: strong clique ⇒ SC, IsC2kFree G 4 ⇒ ¬ C8 ⊑ G, labellings, `acct`
    (|C| ≤ (6 − |F|) + Σ n_x + e(H − U)), the 64 adjacency patterns of G[U] as relabellings of the 11 atlas reps
    (`pattern_bool`, decide on concrete Bool data), `relabelU`, `count_gen` (e(H − U) = popcount of the Q-mask).
  - `K7.k7c_cell`: |W| = 7 and e(H − U) ≥ 18 ⇒ |C| ≤ 49 (Lemma K7C, `K4D10M.K7.k7c`).
  - `MainCore.cell43_core` (rc=0): **G C₈-free (IsC2kFree G 4), Δ(G) ≤ 10, C a strong clique
    (CCKP43M.IsStrongCliqueSet), |U| = 4, compHalfSum (edgeInducedGraph G C hC.1) U = 3 ⇒ C.card ≤ 49**, given the three
    closer hypotheses C7 (7-vertex Q, 13 ≤ E ≤ 17), C6 (6-vertex Q, 13 ≤ E ≤ 15), C8 (K5 + K3, E = 13), each of the form
    `HypJ G (edgeInducedGraph G C hC.1) uu e q cq (REPS r) (44 + |REPS r| − E) → … → False`.
    E ≤ 12 is closed by `CloseLow` (all residuals empty, rc=0).
  - `Close7/Close6/Close8` (gen_cell43.py) prove the closers from the glue + job theorems; `Main.cell43_d10` (same
    statement, no closer hypotheses) — these import Jobs J31–J36 (bad-Q jobs, need the V Mains) and wait for build_allV.
  - Core dispatchers Cell/E<E>D are two-level (qlist/tree/gen_disp.py: blocks E<E>G<k> prove `cores.getD i 0 = N` by
    decide +kernel on the concrete list, then a dite chain). The earlier single 297-arm match went over the 1000 MiB cap
    (see overcap.log). Close7 is split by e(Q) into Close7E13–E17 plus a dispatcher. Main's closer lambdas install
    `letI := Classical.decRel (edgeInducedGraph G C hC.1).Adj` to match the HypJ instance of cell43_core.
  - **Status 04:26 PST: everything compiles rc=0.** That covers V0–V260, NC0–NC26, V/All, Jobs J0–J36, all glue,
    Close7/6/8 and `Main.cell43_d10` (928 MiB). `#print axioms K4D10G.Cell43.cell43_d10` (Cell43/Axioms43.lean) gives
    [propext, Classical.choice, Quot.sound]. No sorry, admit or native_decide; decide is used only on concrete Nat/Bool/list data.
    **Statement (Main.cell43_d10):** let G : SimpleGraph V (Fintype, DecidableEq) satisfy IsC2kFree G 4 and
    ∀ v, G.degree v ≤ 10. Let C be a Finset (Sym2 V) with CCKP43M.IsStrongCliqueSet G C. Let U be a Finset V with
    U.card = 4 and compHalfSum (edgeInducedGraph G C hC.1) U = 3. Then C.card ≤ 49.
    The proof has no closer or other extra hypotheses. Rebuild: lean/rebuild_all.sh, final loop over bridge_modules.txt.
Independently checked: indep_rest/VERDICT5.md (PASS, 2026-12-02): clean topological rebuild of all 1,163 bridge modules
(0 fail, 0 over cap, max VmHWM 945 MiB), byte-identical regeneration of all 1,257 generated .lean files, kernel tamper tests,
`#print axioms` = [propext, Classical.choice, Quot.sound]. (Historical note: at rev 17 the full Δ = 10 theorem was not yet proved; it now is, K4D10Z.Thm.)
Note (VERDICT4): gen43 certificates are not unique (an alternative valid reason at a leaf is accepted; every reason is
re-checked by chk), and a ¬Hyp statement with a flipped m/cq literal is rejected only by a heartbeat timeout (never accepted).
Note (VERDICT5 E7): likewise QTree `.cnt` leaves and the Cell relabel permutations are not unique certificates (by design;
automorphic variants also check). Tamper tests must therefore use non-automorphic, genuinely failing variants.

### Regenerating the (4,3) bridge sources (VERDICT5 E5; verified byte-identical by indep_rest/VERDICT5 checkpoint 3)
Run in this order (paths relative to k4d10/):
1. `cd qlist/tree && gcc -O2 -o q43tree q43tree.c`, then `./q43tree E MREQ 1 > tree_E.txt` for (E, MREQ) = (13,9), (14,8),
   (15,8), (16,7), (17,7). The third argument (ord) must be **1**.
2. `cd gen43cert && python3 gen_jobs.py --emit` (writes lean/src/K4D10G/Jobs/, 113 files; also regenerates gen43cert/jobs/
   JOBS.json and the chain lists, which are therefore not shipped in the PR).
3. `cd qlist/tree && python3 emit_qtree.py 17 16 15 14 13` (QT/, 829 files; this argument order reproduces modules.txt).
4. `CPM=6 python3 gen_cell7.py`, `CPM=6 python3 gen_cell6.py` (CH defaults to 8), `python3 gen_disp.py 13 14 15 16 17`
   (CPM defaults to 6), `python3 gen_cell43.py` (Cell/, 307 files; Cell43/Close*.lean).
5. `cd gen43cert && python3 bridge_order.py` (lean/bridge_modules.txt), then build with lean/rebuild_all.sh.
hwm.sh (VmHWM poll) was fixed per VERDICT5 E3 on 2026-12-02: it now counts only lean processes descended from the runner it
watches (earlier logs could record the previous module's peak while the next waited on the flock).
