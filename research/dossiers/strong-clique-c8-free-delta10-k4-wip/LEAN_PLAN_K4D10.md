# LEAN_PLAN_K4D10 — certificates for the Δ = 10 cells (native, Neon review pending)
Rev 1 (2026-12-01 ~16:05 PST). Rules: standard axioms only; no sorry/admit/native_decide; decide only on concrete Fin
data / closed Nat; ≤ 100 leaves and ≤ 1000 MiB VmHWM per module; one Lean process at a time behind memacct.

## 1. Why CP-SAT / SAT proofs cannot be imported
- CP-SAT (typecp, typecp2) emits no proof. CaDiCaL can emit DRAT/LRAT for a pure CNF, but Lean's only shipped LRAT
  checker path (`bv_decide`, Std.Tactic.BVDecide.LRAT) closes goals via `Lean.ofReduceBool` — a non-standard axiom,
  same class as native_decide — so it is excluded. Checking LRAT by kernel `decide` is allowed in principle (concrete
  data) but a typecp instance as CNF needs order/cardinality encodings over ~10^4 integer type-counts and ~10^6 pattern
  clauses; proofs would be 10^7+ steps, far beyond 1000 MiB per module even split ≤ 100 leaves.
- geng exhaustive lists ((3,4), (2,5), (1,6), (0,7)) have no compact certificate (the orderly-generation tree for
  (14v, ≥ 44 edges) has millions of nodes).
**Conclusion: every machine step must be replaced by an explicit-witness case tree over small concrete data
(K4D11 W70 style), or by a hand lemma.**

## 2. Lean-ready with the K4D11 pipeline (explicit witnesses; reuse w70lib.py / w70tree_gen.py)
| part | data | certificate | est. leaves |
|---|---|---|---|
| (7,0) abstraction | F on 7, n region | trees: infeasible leaf or (cycle, SDR order) | ~6–8k (K4D11: 6,159) |
| (6,0), (6,1) abstraction (w6d) | F on 6 | same | ~1–2k |
| (5,·) Lemma-Q setting (q52_reduce_d10) | F on 5 | Lemma Q (K4D11 `LemmaQ` reusable, Δ-free) + SDR cycles | ~300 |
| (5,·) e_out ≤ 7 (w5_d10) | F on 5 | same | ~300 |
| (4,3) e_out ≤ 11 (wud) | F on 4 | same | < 100 |
| Lemma K7C | K7 − M, |M| ≤ 3 | Ham paths + 6-paths: explicit lists per M (checks/k7c_paths.py) | ~400 path witnesses |
| Lemma K4P, (4,2), (5,0), (3,3), (3,4)[2,2], (2,5) K6·K6 | hand | short structured proofs | – |
| Lemma QH for (4,3) | 136 7-vertex Q | per Q: Ham-path witnesses, Ham-free family by decide on Fin 7 subsets (concrete), cover check | 1,237 (Q,F) jobs → ~1 module per 1–2 Q |

## 3. Not Lean-ready (need new hand lemmas first)
- (7,0) 13 abstraction-bad vectors (typecp): need a "cover-realizer" extension of the W70 abstraction (cover from
  inside C-edges gives realizers through the third vertex, as in the hand proof of B1); target: explicit cycles.
- (5,·) two W5 classes × 11 Q (typecp2); (3,4) residue 89 jobs; (4,3) 233 jobs not closed by QH (typecp2).
- Exterior extremal facts used via geng: (9v, ≥ 20, no dense 7-set) list; (11v, ≥ 30) = K6·K6; (12/13v, ≥ 40) = ∅;
  (14v, ≥ 44) = ∅. Lean currently has only ex(9) = 24 (Lemma B) and ex(11) ≤ 34. Each needs a new proof; (14v, ≥ 44)
  is the hardest (Afzaly–McKay's own proof is a computer search).
**Verdict: Lean build NO-GO for a complete K4D10 theorem before Wed 23:00.** A partial Lean deliverable (the §2 rows,
stated as conditional lemmas with the §3 facts as explicit hypotheses) is feasible but would not give the headline bound.

Sources (checked 2026-12-01): Lean 4.12.0 release notes — bv_decide proofs "use `Lean.ofReduceBool`"; Lean API doc
Lean.Elab.Tactic.BVDecide §Axioms; reference "Validating a Lean Proof" (shows as Lean.trustCompiler); the bv_decide
paper (PACMPL, doi 10.1145/3763167) §4.5: kernel-only LRAT checking is too slow in practice. Std.Tactic.BVDecide.LRAT.check_sound
itself is a kernel theorem, so `check proof cnf = true` by `decide` would be axiom-clean, but only for tiny proofs.

## rev 2 (2026-12-01 ~16:35 PST) — ERRATUM to §1 and the certificate route
- §1 claimed that kernel-checking LRAT is "far over the caps". That is wrong as a blanket claim. This box already has
  **LRATK2** (/workspace/research/LRATK), a kernel-reducible verified LRAT checker with axioms [propext, Quot.sound],
  independently verified (VERIFY_M6.md PASS, 2026-11-28). Measured: d3n10 (14,579 clauses, 2,086 core after trimming)
  in 81 modules, global peak 1.49 GiB (over our 1000 MiB cap; the per-module split must be finer). The M6a certificates
  used 0.86–1.07 GiB per module, with about 480 MB of that as fixed baseline. So LRAT certificates of up to roughly 2k
  trimmed core clauses per module fit under 1000 MiB.
- Consequence: a residue can be certified in Lean if (1) it is encoded as a pure CNF (no CP-SAT integer counts),
  (2) CaDiCaL LRAT plus gen_lratk2 trimming gives a small core, and (3) there is a Lean **bridge** theorem: "a graph
  configuration violating the cell gives a satisfying assignment of this CNF". (3) is the expensive part (cf. the M6b
  bridge: 13 modules, 3,070 lines). The typecp2 type-count model is not a CNF and its bridge involves Hall conditions on
  counts, so a typecp residue needs a **new graph-level CNF encoding** with a simple, formalizable bridge.
- Residues by route:
  - (3,4): now fully explicit (QH + Hub′), so it goes to Lean as explicit witnesses.
  - (4,3): QH closes 1,237 of 1,470 jobs. The 233 left (all have admissible (S,T) pairs, i.e. W-neighbours possible; 32 have
    6- or 8-vertex Q) are not closed by the slot-counting refinement (search/slot43.py: 0 of 201 closed; spare(Q) ≈ 42–46
    is far above the forced incidences). Route: graph-level CNF + LRATK2, or new structural lemmas (U–Q connector paths).
  - (7,0): 13 bad vectors in 5 G[U]-classes. In each, every vertex sits at or near its cap and the obstruction is the
    sharp-lemma lower bound r = min − 2 for low-n pairs (n = 2, 3), so the SDR abstraction cannot close them. Route: same
    as (4,3).
  - geng facts ((1,6), (0,7)): a degeneracy route (delete a min-degree vertex: ex(14, C8 ∩ no-dense-7) bound from
    ex(13) + δ) still rests on ex(n, C8) for n ≤ 13, which is enumeration. A formal route would again be CNF + LRATK2
    (Turán-type instances, size unknown) — not attempted.
- Verdict unchanged for Wed 23:00: no unconditional Lean. A follow-up project after Neon quota returns would be:
  graph-level CNFs for the residues, then LRATK2 (feasibility first: CNF sizes and trimmed cores).

## rev 3 (2026-12-01 ~20:03 PST): full formalization plan after the solver-free closures (§M–§Q). Native, Neon review pending.
**Gate.** No Lean build starts until (a) the independent re-implementation of gen43 from PROOF §P (separate agent, k4d10/indep43/,
which I do not read or touch) agrees with gen43 on all 261 + 8 vectors, and (b) Dee or the coordinator says go. All the
caps still apply: memacct gate, one Lean process at a time, c.sh wrapper, ≤ 1000 MiB VmHWM, ≤ 100 leaves per module,
oleans in /tmp, standard axioms only, decide on concrete data only.

### 3.1 Reused from #265 / #244 / #237 / #226 (unchanged oleans)
KGLow: Dirac (2-connected cycle), weak pancyclicity (e > ⌊n²/4⌋ ⇒ all cycle lengths up to the circumference),
Erdős–Gallai (circumference ≤ c ⇒ e ≤ c(n−1)/2), staircase, sharp lemma (Step5Bipartite_Sharp), weight-8 cycle lemma.
K4D11: `l8_23`, `lemmaB`, `c8free_10_11_le_34`, `hc7_fin7`, `lemmaQ`, `w70lib` tree generator, `cell_gen`, cell framework
(Tutte–Berge barrier, n_x accounting). K4D11's `W70P*` style (generated case trees, ~80 leaves/module) is the template.

### 3.2 New hand lemmas (short structured proofs, ≤ 3 cases each; est. 1–3 modules each)
| lemma | statement | ingredients |
|---|---|---|
| K7C | 7-set, G = K7 − M, |M| ≤ 3, τ(C[K]) ≥ 3 ⇒ |C| ≤ 7(Δ−3) | hc7 Hamilton-connectedness for K7 − M (concrete, decide on Fin 7), P6 facts |
| K4P, K4P′ | §B, §M class 2 | sharp lemma, pigeonhole, explicit C8 |
| §M classes 1–5 | (7,0) residues | SL, K4P/K4P′, fan, two-case (α/β) lemma |
| STAR-c, STAR-d | §O | explicit C8s through the centre |
| SL-commons, triple pigeonhole, 4-connector Hall | ext43 (§N) | card arithmetic on Finsets |
| QH (a)/(b), Hub′ | §J | Hamilton paths of concrete Q (decide on Fin q) |
| (4,2), (5,0), (3,3), (3,4)[2,2], (2,5) K6·K6 | §C, §D | short |

### 3.3 The labelled checkers (STAR rules 1–8, gen43/genU R1–R5): reflective route (recommended)
Measured size of the gen43 search tree on the 261 (4,3) vectors: 271,525 nodes (median 1,070, max 20,739 per vector).
That would be about 2,700 modules of explicit leaves, which is too many. **Plan: a verified checker, as with LRATK2.**
1. Define `check43 : (F : Finset (Fin 4 × Fin 4)) → (m : Fin 4 → ℕ) → (Q : SimpleGraph (Fin q)) → Bool` in Lean.
   Use the same backtracking over labellings lam : Fin q → Finset (Fin 4), with the path tables P_j computed by a
   structurally recursive enumerator over Fin q, and the U-path table UP from the r-bounds by Hall on sorted lists.
2. Prove **one** soundness theorem: given a graph G, a strong clique C, a cell (4,3) with G[U] = K4 − F, C[Q] ≅ Q and
   n ≥ m, if `check43 F m Q = true` then G has a C8. Proof obligations, each a lemma with an explicit cycle:
   - R1: a Q-path concatenated with a U-path is a cycle; vertex count 8; the connectors are distinct by Hall.
   - R2: cover from strong-cliqueness; the admissible set is a minimal sub-cover; monotonicity.
   - R3: pairs.
   - R4, R5: degree and demand counting (Finset.card_biUnion, sum bounds).
   - Labelling completeness: the actual graph induces one labelling, and the checker rejected all of them.
   This is the largest single item, estimated at 3–5k lines in 15–25 modules (cf. the M6b bridge: 13 modules, 3,070 lines).
3. Per job: `check43 F m Q = true := by decide` on concrete data. To fit the caps, split per vector, or per first-level
   label of the highest-degree Q-vertex (that gives ≤ 16 sub-goals, each a sub-search). Kernel cost is not measured yet.
   **Feasibility test first:** one median vector (≈ 1k nodes) and the max vector (20k nodes) under c.sh. If the max exceeds
   1000 MiB, split by first-level label (≤ 16 modules per vector) and add symmetry reduction (Aut(F) × Aut(Q)).
4. genU (|U| = 5, 8 vectors) reuses the same checker, parametric in |U|. STAR (119 vectors) is subsumed by check43,
   which re-closes all of them, so STAR needs no separate Lean.

### 3.4 Abstraction trees (Lean-ready now via w70lib style)
w70d (7,0) tree minus the 13 residues; w6d (6,0)/(6,1); q52_reduce_d10 and w5_d10 ((5,·)); wud ((4,3) with e_out ≤ 11); the
ext43 bad-vector enumeration (badvecsF) and its Hall closures. Estimate 8–12k leaves, about 100–150 modules (K4D11 W70: 6,159
leaves in 76 modules).

### 3.5 List-completeness obligations (these block an unconditional theorem)
| list | used by | size | Lean route |
|---|---|---|---|
| 6- and 7-vertex connected graphs with 12–17 edges (networkx atlas, complete up to iso for ≤ 7 vertices) | (4,3) jobs | 368 Q | **open**. Either make check43 Q-generic over all labelled graphs on Fin 7 (2^21, infeasible), or prove an iso-class enumeration in Lean (orderly generation, heavy). Better: strengthen the rules so the argument is uniform in Q (as STAR-c/d are). Research item. |
| 9-vertex C8-free, ≥ 20 edges, no dense 7-set (geng, 71) + (K7−4)+K3 (10) | (3,4) QH/Hub′ | 81 | open: geng-only |
| 11v ≥ 30 = K6·K6 only; 12v, 13v ≥ 40 = ∅; 10v ≥ 30 = ∅; 14v ≥ 44 = ∅ | (2,5), (1,6), (0,7) | – | partly Lean-ready (see PROOF §R); the residual ranges are open |
**Verdict (rev 3):** with the gen43 independent check passed, Lean can certify every cell argument *conditional on* the
§3.5 lists as hypotheses. An unconditional Lean theorem still needs the §3.5 items, which are research-level (see §R).


## Rev 4 (2026-12-01 20:26 PST) — prototype measurements (native, Neon review pending)
* **R1 soundness module** `K4D10S/R1.lean` (core Lean): `r1_sound` turns an R1 witness (Q-path list a…b, U-path list v…u,
  junctions b~v, u~a, Nodup, length 8) into `IsC8 adj c`; `r1_contra` closes a leaf given `∀ c, ¬IsC8 adj c`.
  451 MiB, axioms [propext]. The Mathlib-Walk variant with plain imports peaks at 1602 MiB (over cap, discarded) ⇒ the
  bridge `IsC8 → Walk.IsCycle ∧ length = 8` must be a module+`--setup` Mathlib module (K4D11 pattern, ≤ 955 MiB there),
  reusing `c2k_of_simpleCycle_2k_list`.
* **Kernel `decide` of the gen43 search**: not cap-feasible. Memory grows ≈1.5–1.6 MiB per search node (whnf cache):
  smallest probed vector DecS0 1557 MiB (rc 137), median DecMed 1545 MiB (rc 137), a single first-level subtree of a
  592-node vector P5 1411 MiB, P6–P8 (16 split sub-theorems) 1012 MiB each. The largest vector (DecMax, 20,739 nodes)
  was not run: it is necessarily larger. Per-node time is fine (P5 ≈ 6 s for 592 nodes).
* **Route adopted**: Python emits certificate trees; Lean checks each leaf with a cheap reason — R1: explicit path
  witnesses (checked by `pathB`/Nodup, discharged by `r1_contra`); R4: counts; empty adm: an uncovered C[Q]-edge with
  both endpoints forbidden; R5: matching lower bound on cover size; R3: certificate design open. Symmetry reduction and
  earlier pruning to shrink trees. Tables are used only positively, so precomputed witnesses (under-approximation) are sound.
* Still gated: no build until indep43 agrees.

## Rev 5 (2026-12-01 21:00 PST) — exterior via §S certificates; gen43 gate status
* **Gate:** indep43 agrees with gen43 vector by vector (PROOF §P, CRITIQUE E28), so the Lean build gate is met. As
  instructed, only prototypes have been run so far.
* **CH(n) replay checker** K4D10S/ChordCheck.lean (core Lean, state = one Nat bitmask, so the kernel's GMP-accelerated
  shift, and, or and pow do the work): instruction list (forbid with 8-cycle witness / degree leaf / branch on all allowed w).
  Measured with `decide +kernel`: CH11 L=11 (226 instructions) 613 MiB, L=10 (293) 656 MiB, L=9 (602) 805 MiB, baseline
  module 451 MiB. That is about 0.6 MiB per instruction, so ≤ about 900 instructions per module. Tampered witness rejected.
  Module counts: n = 11: 3 (all built, rc 0); n = 12: about 8; n = 13: about 35; n = 14: about 300 (needs subtree split:
  `runFrom A F` theorems per subtree, combined by a parent lemma).
* Still to write: soundness of `check` (if check n L cert = true then no C8-free SimpleGraph on Fin n with δ ≥ 4 contains
  the cycle 0…L−1), the relabelling lemma (any L-cycle ↦ 0…L−1 via a Fin-permutation), Dirac from K4D11, LADDER2 as a
  Lean induction, and the Mathlib bridge for IsC8 (module + --setup).
* Size reduction for n = 14 (to do): branch order, longest-cycle forbids, dihedral symmetry of the base cycle.
* (3,4) §T: pairsearch needs certificate emission plus symmetry reduction before Lean (32 M nodes now).

## Rev 6 (2026-12-01 21:17 PST) — CH(9..13) built
* Built: ChordSound (soundness proved) + 116 CH modules; max 782 MiB; ≤ 90 leaves per module; standard axioms.
* Remaining for §S in Lean (all Mathlib, module+--setup): (i) Fin-relabelling lemma (a cycle of length L in G on Fin n
  ⇒ an iso copy g with cycle 0…L−1, preserving C8-freeness and min degree); (ii) bridge Mathlib Walk.IsCycle length 8 ⇔
  C8free's list form (reuse K4D11 c2k_of_simpleCycle_2k_list); (iii) Dirac (K4D11); (iv) LADDER induction: cut-vertex
  split (edges add over the two sides), vertex deletion, dense-free = no 7-set with ≥ 18 edges; (v) the (2,5) equality
  case ⇒ both sides K6.
* ChordCheck.lean (stack-machine variant) is kept only as the timing experiment; the binary T is the route.

## Rev 7 (2026-12-01 21:28 PST) — plans for the remaining Lean pieces
### 7.1 Infrastructure: Mathlib modules within 1000 MiB
`module` files + `lean --setup <json>` (K4D11/KGLow pattern; json from lean/tools/gen_setup.py, a copy of kglow's).
c.sh gets a SETUP=1 mode: generate the json for the target, then run the same runner with `-DElab.async=false
--setup=…`. Gate unchanged. Step 0: measure one tiny Mathlib module (Paths + Walk) — must be ≤ 1000 MiB or the Mathlib
parts are re-planned. Core modules (ChordSound, CH) stay plain (they are 450–782 MiB).
### 7.2 Mathlib bridge for §S (modules K4D10M.*)
- M1 `Cyc8`: `c8_of_eight` (8 injective vertices with cyclic adjacency ⇒ ∃ u (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
  — already compiled once (plain imports, 1602 MiB, discarded).
- M2 `Bridge`: for G : SimpleGraph (Fin n) [DecidableRel], gOf G a b := decide (∃ h : a < n ∧ b < n, G.Adj ⟨a,_⟩ ⟨b,_⟩).
  Lemmas: symmetric, loopless; (no 8-cycle in G) → C8free n (gOf G) via M1 (nodupB → Nodup → injective getD);
  minDegree ≥ 4 → hdeg (filter length over List.range n = card neighborFinset, via Finset.map Fin.valEmbedding).
- M3 `Relabel`: a cycle of length L in G (support list s, Nodup, length L) extends to σ : Equiv.Perm (Fin n) with σ i = s_i
  for i < L (Equiv.extendSubtype; complement cards n − L); G' := G.comap σ.symm-embedding has the cycle 0…L−1, is iso to G
  (C8-freeness and min degree preserved).
- M4 `CHM`: ∀ n ∈ [9,13], G on Fin n, minDegree ≥ 4, C8-free ⇒ no cycle of length L ∈ [9, n] (from CH + M2 + M3).
- M5 `D2C`: + K4D11 `dirac_two_connected_cycle` (check exact hypothesis form) ⇒ 2-connected δ ≥ 4 on 8…13 ⇒ C8.
### 7.3 Ladder induction (K4D10M.Ladder)
Statement LAD(n), n ≤ 13: G on Fin n (or Finset of a type), C8-free, dense-free (no 7-set with ≥ 18 edges) ⇒ |E| ≤ U(n).
Pieces: (a) vertex deletion: |E(G)| = |E(G − v)| + deg v; (b) cut vertex: if G − s disconnected, V − s = A ⊔ B with no
A–B edges, |E| = |E(G[A+s])| + |E(G[B+s])|; (c) disconnected: |E| = |E[A]| + |E[B]|; (d) "no cut vertex, connected,
n ≥ 3" = 2-connected in M5's sense; (e) induction over n by strong induction on Fintype.card with induced subgraphs on
Finsets (avoid Fin re-indexing by stating LAD for Finsets S of an arbitrary Fintype V: G.induce S). Base: n ≤ 7 by
C(n,2) and dense-freeness at 7. Consequences: (1,6), (0,7), (2,5)-equality (both sides complete K6 ⇒ Q ≅ K6·K6, stated
as: ∃ s, two 5-sets, G[A+s] and G[B+s] complete). Estimated 600–900 LOC, ~8 modules.
### 7.4 gen43 certificate trees (K4D10G.*)
Census (search/gen43_reasons.py, all 142 non-star vectors): 1,266,578 R1 prunes inside the labelling recursion; 47,849
complete-labelling leaves: R2-empty with a cheap reason 47,700 (an uncovered C[Q]-edge whose endpoints are each
singleton-bad, i.e. every S containing them has a bad path), R2-empty hard 1, R5 91, R3 57.
Plan: certificate = labelling tree with, per node, the candidate labels rejected by R1 with an explicit witness
(Q-path list + U-path record) — too many (1.27 M). Instead R1 is checked by evaluation against PRECOMPUTED tables
(pj, UP) that are supplied as data with per-entry witnesses (tables are used positively only, so a table that
under-approximates is sound): each table entry is checked once (paths: list checks; U-paths: connector lower bounds
from SL/triple pigeonhole as explicit arithmetic). The kernel then evaluates the labelling recursion on concrete data
(as Check43b), split into subtrees by labelling prefix (state = partial label vector) with split lemmas as in ChordSound.
Soundness proof needed for: tables ⇒ C8 (R1/R2/R3 via r1_sound-style list lemmas), R4/R5 counting, recursion
completeness (every labelling is visited). Measured node cost (DecMed) ≈ 1.5 MiB/node ⇒ ≤ ~350 nodes/module; total
labelling nodes ≈ 1.3 M candidate tests / 16 ≈ 80–100 k nodes ⇒ ~300 modules. Cost reduction before building:
symmetry of Q (automorphisms) and of U (F-automorphisms), and stronger early R2 checks.
### 7.5 §T symmetry reduction
Degree-sorting inside the four blocks (SORTB) reduced 32.2 M → 15.0 M nodes, 32 survivors (all hub-type) — not enough.
Next: (i) §U-style up-closed leaf "no admissible pair already" (P is up-closed) — that turns many deep branches into
leaves; (ii) lexicographic row order inside blocks. Target ≤ 200 k nodes before Lean (ChordSound-style, ~250 modules).
### 7.6 §U
268 k nodes, 18.6 k QH leaves (kernel QH ≈ 128×128 scan per leaf: too slow). Plan: QH-leaf certificate = for each
Ham-free S, the vertex set X(S) and an uncovered edge, i.e. a witness list per S (≤ 128 entries); or reduce by applying
QH leaves only at e-edge complete graphs and canonical augmentation. Defer until 7.1–7.3 are built.
### Order: 7.1 step 0 → 7.2 M1–M4 → 7.3 → (7.5, 7.6 reductions in C) → 7.4.

## Rev 8 (2026-12-01 21:39 PST): 7.2 DONE (native, Neon review pending)
- M1 Cyc8 (671 MiB), M2 Bridge (gOf, gOf_symm/loop, c8free_of, hdeg_of, relabel_g; 737 MiB), M4 CHM (chM; 767 MiB),
  M5 D2C (d2c, imports KGLow.Woodall_Dirac; 811 MiB). M3 Relabel was folded into Bridge.relabel_g. Axioms std.
- KGLow oleans: snapshot copy /tmp/K4D10/kglow_olean of /tmp/KGLOW/olean (read-only use; sources in the Woodall dossier
  of the same repo). c.sh KGL=1 adds them to the setup.
- CH certificate modules rebuilt as `module` (needed so Mathlib-side modules can import them): 116/116, max 568 MiB.
- Next: 7.3 LAD.

## Rev 9 (2026-12-01 21:47 PST): 7.3 DONE (native, Neon review pending)
- K4D10M.DW (chW, d2cW on any Fintype; 813 MiB), LadA (pc/dS/RT/Conn; pc_le, pc_erase, pc_split, pc_eq_sum, exists_low,
  pre_of_conn, split_of_not_conn; 703 MiB), Ladder (P table, lad, cor13, cor1415; 862 MiB), LadE (pc_induce, edge forms;
  814 MiB), LadU (k6k6; 834 MiB). About 550 LOC, 5 modules (estimate was 600–900, ~8). Std axioms.
- Remaining Lean pieces: 7.4 gen43 certificate trees (largest), 7.5 §T reduction, the §R cell-level glue, and the hand
  lemmas (K7C, K4P/K4P′, SL, §M classes, STAR) as explicit-witness Mathlib lemmas. §U is dropped (list trivially complete).
- Next measurement: 7.5 (§T) node count after the up-closed "no admissible pair" leaf; and a 7.4 prototype on one family.

## Rev 10 (2026-12-01 21:52 PST): hand-lemma modules started (native, Neon review pending)
- K4D10M.SL: SC (strong clique C ≤ G), c8_list (8 listed distinct vertices ⇒ cycleGraph 8 ⊑ G), sl_c8 / sl (sharp lemma,
  Finset form: |A|, |B| ≥ 3 ⇒ C8). 733 MiB. K4D10M.K4P: k4p, k4p' (Lemmas K4P, K4P′ with abstract R-sets). 741 MiB. Std axioms.
- Next candidates, in order: (a) the §M class lemmas as statements over an abstract (U, W, n, cap) record using sl/k4p;
  (b) Lemma Q's Q-path facts P34/PH/H for D ⊇ K5 − 2 edges — must be proved by hand (no decide over graphs), est. 300 LOC;
  (c) K7C (needs Hamilton-connectedness of K7 − M, |M| ≤ 3, by hand); (d) 7.5 §T node reduction in C (32 M → target
  ≤ 200 k) before any §T certificate; (e) 7.4 gen43 certificate prototype on one family.
- §U dropped (Q-list trivially complete, indep_rest).

## Rev 11 (2026-12-01 22:09 PST) (native, Neon review pending)
- Durability: lean/rebuild_all.sh rebuilt EVERYTHING from persistent sources in one run (9 KGLow from lean/kglow_src,
  ChordSound, 116/116 CH modules max 569 MiB, 13 K4D10M modules max 862 MiB); 18 theorems, all [propext, Classical.choice,
  Quot.sound]. Oleans stay in /tmp (rule); only sources + recipe are on /workspace.
- (a) DONE in reusable form: K4D10M.Classes: sl_or (SL either-or), k4sl (SL + K4P: §M classes 3, 4; (6,1); (5,·) K4+K1),
  k4psl' (SL + K4P′: §M class 2). 741 MiB, std axioms. Classes 1 and 5 (bespoke path arguments) not yet.
- (b) Lemma Q path facts P34/PH/(H) for D ⊇ K5 − 2 edges: by-hand Lean proof is much costlier than estimated (P4 and PH
  are counting arguments over orderings, each needing fibre bounds); **decision point**: either allow `decide` over the 56
  concrete edge-deletion patterns of K5 on Fin 5 (finite concrete data, but it is a quantification over 5-vertex graphs,
  which the current rule forbids), or build a small ChordSound-style certificate checker for path facts. Not started
  pending that decision.
- (d) §T: the dense-freeness leaf bound (e ≤ 17 + d⁺x + d⁺y − [xy]⁺) only cuts 15.0 M → 14.3 M nodes (pairsearch2.c,
  ps20sd.out; same 32 survivors). Labelled edge-branching cannot reach the ~200 k target; it needs orderly/canonical
  generation, whose completeness proof in Lean is a project in itself. **Dead end for the current §T route**; §T stays
  computational (independently reproduced in indep_st).

## Rev 12 (2026-12-01 22:22 PST): (b) DONE via the PathCert checker (native, Neon review pending)
- K4D10S.PathCert: tree certificates `PT` (wit / cnt / split on a pair), checker `pchk`, soundness `pchk_top`
  (accepted tree ∧ g symmetric ∧ ≤ k non-edges on n vertices ⇒ ∃ witness walk satisfying `ok`). PathOK: `okPath`, `okHam`.
- K4D10S.LQ.M0–M59: 25 + 25 + 100 certificate theorems, each `pchk 5 2 ok [] [] t = true := by decide +kernel` on concrete data,
  ≤ 90 leaves per module, peak ≤ 239 MiB. LQD dispatches them (pathcert/gendisp.py regenerates LQD.lean, byte-identical).
- K4D10M.LQPath: transports to a 5-set Q of any SimpleGraph via Q.equivFinOfCardEq: `lq_p3`, `lq_p4`, `lq_ham`.
- K4D10M.LemmaQ: `cover3` and `lemmaQ` (closing rules j = 3, 4, 5 and the K4D11 §9 case split). Peak 758 MiB.
- Axioms.lean: 24 theorems, all [propext, Classical.choice, Quot.sound]. rebuild_all.sh updated.
- Next, in order: §M classes 1 and 5; (c) K7C reusing PathCert (n = 7, k = 3, Hamilton-connectedness); (e) gen43 prototype.

## Rev 13 (2026-12-01 22:25 PST): §M classes 1 and 5 DONE (native, Neon review pending)
- K4D10M.Class15: `sl_cn` (SL as a bound on common W-neighbours), `class5`, `class1`. 782 MiB, standard axioms. All of §M's
  hand lemmas (SL, K4P, K4P′, classes 1–5) are now Lean. The w70d vector enumeration (which vectors are open) is still computational.
- Axioms.lean: 26 theorems. rebuild_all.sh includes Class15.
- Next: (c) K7C reusing PathCert, then (e) gen43 prototype.

## Rev 14 (2026-12-01 22:35 PST): (c) K7C DONE, reusing PathCert (native, Neon review pending)
- K4D10S.PathOKN (`okPathN n L p q`), K4D10S.K7.P0–P166 (168 certificate parts, each a `def` plus a `decide +kernel` check at its
  (A, F), ≤ 89 leaves per module, peak ≤ 259 MiB). K4D10S.K7.C reassembles the 42 trees: `simp only` unfolds pchk on the
  split nodes and rewrites with the part theorems. K4D10S.K7D dispatches them. Generator: pathcert/genk7.py, using the pathgen2
  heuristic (most frequent undecided pair).
- K4D10M.K7Path: `k7_ham` (HC7-3), `k7_p6`. A first version used `simp [okPathN, nodupN]` on 8-deep list cases; it hit 1,327 MiB
  and was discarded (logged in lean/notes/overcap.log). The rewrite uses `okPathN_spec` + `List.Nodup.map_on` and peaks at 676 MiB.
- K4D10M.K7C: `k7c_i`, `k7c_i_card`, `k7c_ii`, `k7c_iv`. K4D10M.K7Count: `k7c` (|C| ≤ 7(Δ − 3)), 787 MiB.
- Axioms.lean: 32 theorems, standard axioms. rebuild_all.sh includes all of the above.
- Next: (e) gen43 certificate prototype.

## Rev 15 (2026-12-01 23:05 PST): (e) gen43 certificate prototype WORKS (native, Neon review pending)
- Route: certificate tree for the labelling search of K4D10C.Check43b (copied unchanged into the module K4D10G.Check).
  `GC` = skip | cap u | r2 u a b | full | node children. The checker `chk` and the proved `chk_sound`
  (chk = true ⇒ recL = false) live in K4D10G.Cert. Leaf reasons are cheap: R4 cap; R2-empty, an uncovered C[Q]-edge with both
  ends singleton-bad (proof: `adm_nil` via Nat.testBit_and); `full` = the kernel evaluates wcheck, 1 per vector so far.
- The context is a literal `ctxLit`. `mkCtx … = ctxLit` is checked in pieces (K4D10G.CtxT: ptab row by row, upTab, then mkCtxT on
  the literal tables), and `orderQ ctxLit` is checked by the kernel. The tree is cut into parts of ≤ 90 certificate leaves, and the
  part theorems are combined by `recL_cons` with a 16-way match (no decide over graphs; every decide is on concrete data).
- Measured (all rc 0, standard axioms):

  | vector | search nodes | modules | peak memory |
  |---|---|---|---|
  | C6_15_8 | 592 | 21 | 672 MiB |
  | C7_16_334 (median) | 1,070 | 48 | 860 MiB, the unsplit Ctx; split Ctx is cheaper |
  | K5+K3 (max) | 20,739 | 191 | 576 MiB, about 7 min |

  The old direct `decide` used 1,557 MiB on the smallest vector (rc 137).
- Scale estimate for all 261 vectors: about 150 k certificate leaves, i.e. about 2,000 part modules at about 2 s each, ≈ 1–1.5 h of
  Lean. Symmetry (Aut(F) × Aut(Q)) would cut this.
- What this proves: `check43 q cq F m = false` for the vector. Still open (rev 3.3 item 2, the large one): the graph-level
  soundness of check43 (an actual G, C, cell (4,3) induces a labelling that recL accepts, and R1–R5 hold with the tables).
  With that theorem, these certificates close (4,3) in Lean.

## rev 16 (2026-12-01 23:47 PST): rev 3.3 item 2 done, check43 graph-level soundness (native, Neon review pending)
K4D10G modules, all rc=0, standard axioms (K4D10G.SoundAx):
| module | content |
|---|---|
| PathSpec | Q-paths from pathEx / pjRaw |
| TabSpec | r1forb / r2bad / h7 / conf bits |
| UpSpec | badUp gives a USkel (sorted Hall bounds) |
| UPathG, UPathS | greedy SDR, expanded G-path |
| World | Hyp; SL, triple pigeonhole, cap |
| R1 | r1_ok |
| Bits | bit removal, OR-fold, popc, minimal cover |
| W | S_t avoids bmask, Ham-free, covers; adm_sub; St_compat |
| Count | deg_ok, cnt_cap, nW_le, r5 |
| Sound | wcheck_true, recL_true, check43_sound, not_hyp_of_closed |
About 2,000 lines, against the 3–5k estimate; peak 739 MiB.
All 261 vectors are emitted with certificates (lean/src/K4D10G/V, not in the PR; regenerate with gen43cert/emit_all.py; sha256 in gen43cert/V_SHA256.txt). They are building one module at a time (gen43cert/build_allV.sh).
Still outside Lean for the (4,3) cell:
- the reduction to exactly these 261 vectors: Q-list completeness (§U), the QH/ext43/STAR closures (§J, §N, §O) and the cell split;
- per-vector glue `¬ Hyp` from `closed` (one line each; to generate after the build).

## rev 17 (2026-12-02 00:16 PST): bridge B1–B3, vector reduction per job in Lean (native, Neon review pending)
New K4D10G modules (all rc=0, peak ≤ 944 MiB, certificate-checker style, no decide over graphs):
| module | content |
|---|---|
| World (refactor) | `HypU` = the U-only part of `Hyp` (sc, free, deg, uinj, gU, Fdeg, nbig); `Hyp.toU`; XS_sl, cSL_le, NO_cap, XS_rB take HypU |
| UCyc (B1) | `closesU F m` (ext43 4-connector rule over the 6 cyclic orders of U) and `closesU_sound : HypU G C uu F m → closesU F m = true → False` |
| QH (B2) | Lemma QH with path certificates: `qhCert q cq pw Lf A` (explicit C[Q]-paths, Ham-free list, pair scan); `qh_bound : Hyp … → qhCert … → m_u ≤ A`; `qh_closed` |
| Box (B3) | `HypJ G C uu e q cq F need` (Hyp without m, plus need ≤ Σ_x n_x); `dom_box`; `classOK F need R`; `job_core`, `job_qh`, `job_bad` |
| Jobs/Cls0–5 | 36 class certificates `classOK F need R = true` (every box vector closesU or in R) |
| Jobs/QH0–69 | 280 Lemma QH certificates (one per 7-vertex Q of a QH-closed job) |
| Jobs/J0–36 | 1,470 job theorems `job<i> : HypJ G C uu e q cq F need → False` (1,237 via job_qh, 233 via job_bad with the gen43 vectors; J31–J36 import V Mains) |
Generator: gen43cert/gen_jobs.py (Python mirrors of capU/rB/closesU/box checked against ext43.closes on every box vector,
R(F,need) = ext43's bad list for each of the 233 open jobs, QH certificate assertions). The STAR family (§O) is covered by
the gen43 vectors, so §O is not needed in Lean. Remaining for an unconditional (4,3) cell:
- B4: Q-list completeness (§U) as a Lean certificate tree over labelled 7-vertex edge masks (COUNT/DEG/QH-core/ISO leaves),
  plus Q- and U-relabelling invariance of HypJ;
- B5: the cell setup from the KGen framework at Δ = 10 (acct_raw gives need ≤ Σ n_x; Q = non-singleton components of H−U).

### rev 18 (2026-12-02 01:05 PST): B4 and B5 written
| module | content | status |
|---|---|---|
| QT/E13–E17 (820) | Q-list tree certificates `root : PQ E cores survs 0 0` | rc=0 |
| QGlue, QHSplit, QDefs | qmOf/cqOf, relabel/sort WLOG, core_close, iso_contra; `qhCert_intro` (chunked pair scans) | rc=0 |
| Cell/Cls0–24, E*C*, E*D | classes for all (E ≤ 17, F rep), core QH certificates (CPM=6, ≤ 817 MiB), dispatchers | building (cellA) |
| Cell/E*F* (28) | 7-vertex glue `q7` | E17 rc=0 (pre-split); E13–E16 wait on J32–J36 |
| Q6, Cell/Q6E13–15, Q6E*F* (10) | 6-vertex enumeration `go6` + glue `q6` | Q6, enum rc=0; glue waits on J31 |
| Cell43/Comp | `comp_shape` (T = 3 ⇒ |W| ≤ 7 or K5 + K3) | rc=0 |
| Cell43/Pat, Setup, Count, K7 | patterns of G[U], relabelU, setQ, acct, count_gen, k7c_cell | rc=0 |
| Cell43/CloseLow | E ≤ 12 | rc=0 |
| Cell43/MainCore | `cell43_core` (cell from closer hypotheses C7, C6, C8) | rc=0 |
| Cell43/Close7E13–17, Close7, Close6, Close8, Main, Axioms43 | closers and `cell43_d10`: axioms [propext, Classical.choice, Quot.sound] | rc=0 (04:26 PST); independent check pending |

### rev 19 (2026-12-02 06:40 PST): cell assembly (native, Neon review pending)
| module | content | status |
|---|---|---|
| K4D10V/Graph | `cell52` (5,2) | rc=0 (970 MiB) |
| K4D10X/Graph | `cell6` (6,0),(6,1); tree modules T80/T87/T101/T103/T104 split (overcap.log) | rc=0 (904 MiB) |
| K4D10Y/K75, K75D, Path5 | 5-path certificates in 7-sets with ≤ 4 missing pairs; `k7_p5` | rc=0 |
| K4D10Y/Cell34 | accounting, comp34 shapes, case22/case31 closed by C8; `cell34_of_big` from `Big34` (Q.card = 8 ∨ 9) | rc=0 (913 MiB) |
| K4D10Y/HamCert, H8 (690 modules) | Hamilton-cycle certificate checker (`hchk_sound`) and 8-vertex tree (≤ 8 non-edges, δ ≥ 3 ⇒ Hamiltonian) | rc=0 (all 690) |
| K4D10Y/Q8 | `big34_of_9`: Big34 reduces to `Big34_9` (Q.card = 9) | rc=0 (892 MiB) |
| K4D10W/Graph | (7,0) `cell70` | rc=0 (896 MiB) |
| K4D10Y/Main | `le49_of_big9`: C.card ≤ 49 conditional on Big34_9 | rc=0 (826 MiB after the E1 fix; the earlier 985 did not reproduce, VERDICT6 measured 1017–1029) |
| K4D10Y/Thm | `c8free_strongClique_le_d10_of_big9` + maxDegree / Fin variants (K4D11 shape) | rc=0 (836 MiB after the E1 fix; earlier 1021–1036 per VERDICT6); axioms [propext, Classical.choice, Quot.sound] |

Open: Big34_9 (single 9-vertex exterior component in (3,4)). Needs §T (71 Hub′ graphs, A(Q) ≤ 4) as a symmetry-reduced certificate.

### rev 20 (2026-12-02 07:50 PST): VERDICT6 errata (native, Neon review pending)
- E1: Main/Thm restructured. K4D10Y.Stmt holds `Cell` (= OpenCell body) and `Big34_9` (moved out of Q8). Thin interfaces
  K4D10Y.I.* import each cell module privately (non-`public` import), so importers load only the Stmt closure (363 local
  modules instead of 6,952). HWM: Main 826, Thm 836, interfaces ≤ 949 (lean/notes/assembly_hwm_1202.txt).
- E2: VmHWM for the assembly modules is now logged in that file.
- E3: K4D10X.Var recompiled 07:48 PST (rc=0, 763 MiB). Its dependents were not rebuilt; VERDICT6 found the rebuild byte-identical.
- E5: no combined Δ ≥ 10 wrapper yet. It needs the #265 K4D11 oleans in this build, and Δ = 10 is still conditional on Big34_9.
- E7: hamcert/README.md records that only build8d.py and gen8.py are used, and that tree8d.pkl regenerates.

### rev 21 (2026-12-02 09:55 PST): Big34_9 DONE, unconditional theorem compiles (native, Neon review pending)
Route (1) of the brief: executable checker + kernel soundness + symmetry-broken certificate (details big9/README.md).
* Prototype measurements: raw labelled search 12.1 M nodes; with count bounds and vertex order 465 k; 2-level individualisation
  (max-degree v0, max-degree v1 ∈ N(v0), 6 cells, degree-sorted) 34.5 k nodes, 17,309 leaves (3,966 QH), 42,724 C8 forbids,
  3 survivors (Hub′ graphs). Python mirror of `chk` replays all 120 roots.
* Lean: K4D10Z.Sound/Chk (checker + `chk_sound`, core), K4D10Z.Root, 395 certificate modules K4D10Z.P.* (≤ 100 leaves,
  decide +kernel in chunks of weight ≤ 12; max VmHWM 619 MiB), K4D10Z.Roots (`res_root`), K4D10Z.Surv (hub facts F1/F2),
  K4D10Z.Norm (normalisation, Mathlib), K4D10Z.Bridge (`big34_9_of`: QH counting + survivor hub argument, 903 MiB),
  K4D10Z.Big9 (`big34_9_holds`, 838), K4D10Z.Thm (unconditional, 855). Axioms [propext, Classical.choice, Quot.sound].
* Rebuild: lean/rebuild_asm.sh (assembly + K4D10Z), called from rebuild_all.sh. Not yet run end to end in one go.
* E5 (combined Δ ≥ 10 wrapper with #265) still only noted.

### rev 22 (2026-12-02 16:20 PST): VERDICT7 errata (reproducibility; native, Neon review pending)
indep_rest/VERDICT7.md: PASS on the math (statements, Norm WLOG, Bridge counting, survivors = Hub′ graphs, axioms, clean rebuild
36,894/36,895 byte-identical, 13/13 tampers rejected, regeneration). Errata fixed:
- E1/E8: big9/b9c.sh is now in the PR (sync_pr.sh copies big9/*.sh) and exits 0 iff every module built within 1000 MiB.
- E2: exterior/certsplit.py finds the certificates in exterior/certs/ (PR layout) or exterior/ (CERTDIR overrides) and rewrites a
  file only on change; buildch.sh stops at the first failure. Regenerated CH sources: 116/116 identical. cert_chord_14.json is kept
  for the record only (LADDER3 shows CH(14) is not needed; no module uses it).
- E3: rebuild_all.sh regenerates src/K4D10G/V (3,945 files, not in the PR) with gen43cert/emit_all.py + gen_noconf.py when missing
  (~80 s) and always checks them against gen43cert/V_SHA256.txt. No __pycache__ is committed (sync_pr.sh prunes it).
- E4/E5: big9/gen9lean.py now also writes Roots.lean, build_list.txt and surv.txt; it and big9/gensurv.py write to `--out DIR`
  (default big9/genlean) and touch the live tree only with `--install`. `gen9lean.py 400 4; gensurv.py` reproduce Root, Roots,
  395 parts, Surv, modules.txt, build_list.txt, surv.txt byte-identically.
- E6: kglow_rebuild.sh also builds KGLow.Staircase_Expand and KGLow.Step5Bipartite_Sharp (SHA256SUMS.extra; cK.sh KGN=1).
- E7: plain (non-SETUP) c.sh/cK.sh runs pass -DElab.async=false (K4D10Z.Sound/Chk).
- E9: K4D10Z.Root rebuilt in the shipped tree (olean.private now current).
- E10: K4D10X.T98 and T91 split with w60d10/split6.py (first branch -> T98p/T91p; assembly_modules.txt regenerated, 1,474):
  VmHWM T91p 893, T91 812, T98p 894, T98 813 MiB (hwm.sh). c.sh/cK.sh now enforce CAP (default 1000 MiB): over-cap outputs are
  deleted, logged in notes/overcap.log and reported as rc=99.
- Restartable: RESUME=1 (c.sh/cK.sh/b9c.sh skip modules with a success marker newer than the source). lean/rebuild_scratch.sh runs
  rebuild_all.sh from empty olean dirs on a `git archive` copy of the PR dossier in a private mount namespace.
- Environmental aborts: the first scratch run stopped at K4D10G.Cert with the known nondeterministic "INTERNAL PANIC: out of memory"
  at ~254 MiB (notes/overcap.log 2026-12-01 22:53). c.sh/cK.sh/b9c.sh now retry a module up to 3 times when the Lean output shows
  that panic or "failed to create thread"; any other failure stops the build.
- Scratch run 2 stopped (correctly) at K4D10F.MainC: VmHWM 1001 MiB > 1000 under the new cap (all 27,535 artifacts built before it were
  byte-identical to the shipped ones). MainC imported K4D10G.Cell43.Main publicly; it now imports the thin interface K4D10F.C43
  (`cell43`, = cell43_d10, importing Cell43.Main privately). Shipped tree rebuilt: C43 935, MainC 902, I.Frame 844, Small 883,
  I.C42 839, Y.Main 851, Y.Thm 847, Z.Thm 847 MiB, all rc=0; assembly_modules.txt regenerated (1,475).

### rev 23 (2026-12-03 03:05 PST): scratch rebuild PASS (closes VERDICT7 reproducibility and Neon #269 N1; native)
- lean/rebuild_scratch.sh /tmp/K4D10V7S: rebuild_all.sh from empty olean dirs on a `git archive` copy reached ALL_DONE, exit 0, at
  cdb14ca (2026-12-03 02:45 PST; restarted twice, see rev 22). A RESUME pass with the final scripts at 77ad6e0 also exited 0.
- Comparison (v7fix/cmp_scratch.py): 36,910 artifacts (olean + kglow_olean). 18 shipped K4D10X oleans (T92-T107, T101p, T103p,
  T104p) were stale, from before the T91p/T98p split, and differed in 6 bytes of stored import data. They were recompiled in the
  shipped tree. The result is 36,910/36,910 byte-identical.
- Final axioms (scratch K4D10Z.Thm): c8free_strongClique_le_d10, …_maxDegree_d10, …_fin_d10, big34_9_holds:
  [propext, Classical.choice, Quot.sound].
- Memory: every module ≤ 1000 MiB; the peak is 999 MiB (K4D10X.T94), so the margin is thin there. If a future toolchain pushes
  T94/T13 over the cap, split them with w60d10/split6.py as was done for T91/T98.
- Neon reviews: NEON_REVIEW_269.md (ACCEPT-AFTER-FIXES; errata N1-N9 in CRITIQUE_K4D10.md, all fixed/closed).

