# CRITIQUE_K4D10 — self-critique with binding errata (native, Neon review pending)
Revision 1 (2026-12-01 ~13:20 PST). Same native coordinator as PLAN; not independent.

## Verdict: Lean build **NO-GO** (rev 1). Open cells O1–O6 (PLAN §4) have no proof; (7,0)/(5,·)/(6,·) are closed
only by CP-SAT relaxations without Lean-checkable certificates. No PR until every cell has a paper proof.

## Binding errata
- **E1 (soundness of typecp/typecp2).** Neon must re-check each encoded condition is *necessary*:
  (a) w.l.o.g. G = G[V(C)] (vertices outside V(C) are irrelevant to C8-freeness-of-a-subgraph and to strong cliqueness);
  (b) T = 0 / singleton components ⇒ external vertices have C-edges only into U; (c) t_type ≤ Δ (each type has a C-nbr
  in U); (d) cover constraints are exact; (e) ext/ext F-pairs: only min(|A|,|B|) ≤ 2 (K_{3,3} + x, y ⊇ C8) is used;
  (f) only "connector" C8s (no two consecutive external vertices) are forbidden, via Hall on type counts — a relaxation.
  Positive controls: hairy K7 (49, cell (7,0)) and K6-hairy + K2 (46, cell (6,1)) are FEASIBLE; target 50 INFEASIBLE.
- **E2.** (7,0) runs for B3–B5 impose n ≥ m for a bad minimal vector m. Valid because every violating n dominates some
  minimal vector of sum 29 + |F| (C_in ≤ 21 − |F|), and the w70d SDR condition is monotone in n (as K4D11 E8).
- **E3 (Lean gap).** CP-SAT INFEASIBLE is not a Lean proof. Needed: explicit-witness trees (as K4D11 W70) or hand proofs
  for the 13 bad (7,0) vectors and for every (5,·)/(6,·) F-class; the cover and Hall steps must be Lean lemmas.
- **E4.** Lemma K7C (PLAN §2) is new. Check step (iv): C-edges ua, vb (a, b ∉ K) — u~b or v~a gives a vertex with two
  K-neighbours (excluded by (i)); a = b likewise; a~b closes u a b v + 4 interior vertices. Requires Δ ≥ 7.
- **E5.** (4,2)/(5,0) hand closure assumes |C| ≥ 50 forces e(G[U]) = 0 and n ≡ 10; for (4,2) also e(H−U) = 10 (K5 comp).
- **E6.** Wall-2 staircase arithmetic is NOT used at Δ = 10 for |U| ∈ {5,6}; typecp2 replaces it (E1, E3 apply).
- **E7.** Dense exterior cells: K4D11's (2,5) proof (pancyclicity + Erdős–Gallai) fails at e = 30 on 11 vertices;
  dense7.py shows K6·K6 (11 v, 30 e) and K3 ∨ (I6 + e) (9 v, 22 e) have no 7-set with ≥ 18 edges, so K7C alone
  does not close O1/O3. Lean currently has ex(11) ≤ 34 only; (0,7) needs ≤ 49 on 15 vertices.
- **E8.** Simulated annealing (search/sa.py) is heuristic: best 49 at Δ = 10 (hairy K7, also rediscovered from a random
  start on 52 vertices); at Δ = 8 random starts reached only 32 < 35 — weak evidence only.
- **E9 (citation).** Afzaly–McKay ex values (checks/external of k4d11) used only in the cell map, not in proofs.

## Rev 2 additions (2026-12-01 ~14:10 PST)
- **E10.** typecp2 `maxconn` drops C8 patterns with more connectors: still a sound relaxation (fewer constraints).
- **E11.** geng PRUNE (tools/nauty2_8_9/c8prune.c) prunes on (a) a C8 through the newest vertex, (b) [-DDENSE7] a 7-set
  through the newest vertex with ≥ 18 edges. Both properties are inherited by induced subgraphs, and geng builds every
  graph from an induced subgraph, so the lists are complete. Cross-check: ex(n,C8), n = 8..13, matches Afzaly–McKay.
  Neon must check that `-D10` (max degree) and `-c` (connected) are legitimate: components of H−U are connected C-graphs
  and Δ(C) ≤ Δ(G) ≤ 10.
- **E12.** (2,5) K6·K6 hand proof and (3,4)[2,2] are new; the K4P hypothesis must use |R_t| ≥ 3 and Σ|R_t| > |N_ext(v)|
  (the (5,·) vectors with n_t = 6 give |R_t| ≥ 4 only).
- **E13.** Cell enumeration completeness: Neon must re-derive the cell list (|U|+T ≤ 7) and the component partitions
  used in (4,3) ([3] 6/7-vertex 12–17 edges; [2,1] K5+K3, K5+P3, (K5−e)+K3), (3,4) ([4] 8/9-vertex; [3,1] (K7−4)+K3;
  [2,2]), (2,5), (1,6), (0,7).
- **E14 (process).** 13:55 gate went to −1078 MB because a stale run43.sh duplicated cells43.py. Now one job at a time
  (search/runq.sh) and gatepause.sh SIGSTOPs while the gate is negative.
- Verdict unchanged until cells43/cells34/15v finish: then "every cell closed natively (computer-assisted)". Lean GO
  would still require replacing CP-SAT INFEASIBLE by Lean-checkable witnesses (E3) — estimate: multi-day.

## Rev 3 additions (2026-12-01 ~15:45 PST)
- **E15.** (0,7) uses "δ ≤ 6 for 50 edges on 15 vertices" and the geng count (14v, ≥ 44, Δ ≤ 10) = 0; Neon should also
  re-run genc8 14 44:99 with and without -D10.
- **E16.** (3,4)[3,1] exactly-17 case assumes G[K] = C[K] (if G[K] has ≥ 18 edges, K7C applies to G[K] with τ(C[K]) ≥ 3).
  typecp2 models extra G-edges inside Q as variables, so this is not an extra assumption in the CP model.
- **E17.** cells34 JOBFAIL (memory) is not a result; (3,4) is closed only when the rerun is INFEASIBLE.
- **E18.** The relaxations use typecp2 with maxconn = 1 (patterns with ≤ 1 connector), escalating to 2 on failure.
  Every reported INFEASIBLE is from a sound relaxation; Neon must re-check typecp2.py line by line (E1).

## E19 (rev 4, 2026-12-01 ~16:20 PST) — QH soundness and scope
- QH(b) uses only the C8 x a p′ … p x (6-vertex Q-path + x + a). That direction is safe: it can only forbid W-neighbours,
  never invent them. Mandatory Neon check: path lengths (P7 for outside pairs, P6 for the xa pair), that p ≠ p′ is
  needed, and that a ∈ W has no neighbour in U other than via C-edges counted in n.
- Lemma Hub needs "every cover contains ≥ 2 hubs". It holds for Q9_0 and Q9_2 (hub triangle) and FAILS for Q9_1
  (self-caught: cover {8} ∪ leaves), so Q9_1 stays CP-SAT-only. Neon: recheck incidence counting when a W-vertex sees 2 hubs.
- The (3,4) JOBFAIL is now closed by QH alone; the CP-SAT rerun (rerun34.sh) stays as an independent cross-check.

## E20 (rev 5, 2026-12-01 ~16:35 PST) — self-erratum on LEAN_PLAN §1
- "Kernel LRAT is far over the caps" was overstated: LRATK2 (verified, [propext, Quot.sound]) handles cores of about 2k
  clauses per module at 0.86–1.07 GiB. Binding: any Lean plan for the residues must size its CNFs and trimmed cores
  against LRATK2's measured scaling before claiming GO or NO-GO.
- (4,3) slot-counting refinement tested and rejected (0 of 201). Recorded so it is not retried.

## E21 (auto, 2026-12-01 17:09 PST)
- (4,3) closure rests on 233 typecp2 INFEASIBLE results (CP-SAT, no certificate). Binding: these, the 13 (7,0) results and the
  geng facts must be listed as unverified computer steps in any claim.

## E22 (rev 6, 2026-12-01 ~19:15 PST): self-review of PROOF §M ((7,0) by hand)
Binding checks, done natively; Neon must re-check them all:
1. Reduction to the 13 vectors: w70d enumerates every n with Σ n = need and n ≤ cap (not only minimal ones). SDR success is
   monotone in n, so openness is downward closed and a violating n (Σ ≥ need) dominates an open m with Σ = need. ✓
   Atlas F is up to isomorphism, so relabel before applying §M. ✓
2. "At cap ⇒ N_W(x) = N^C_W(x)" needs every G-neighbour of x outside U to lie in W (w.l.o.g. G = G[V(C)]: deleting non-V(C)
   vertices keeps C8-freeness, strong-cliqueness (joining edges have both ends in V(C)) and lowers degrees). ✓
3. SL orientation: A_xy = C-neighbours of x not adjacent to y. Each use in §M was rechecked for which side is ≥ 3:
   - class 4: |A_vk| ≥ 3 since |N(k) ∩ W| ≤ 7 < 10 = n_v − 2;
   - class 3, n_6 = 9: both branches considered;
   - class 1 (β): |B| ≥ 7.
   checks/hand70_check.py asserts every number (ALL OK).
4. Distinctness in every explicit 8-cycle: U-vertices are distinct by construction; W-vertices are chosen sequentially with
   the stated slack (≥ 1 choice left each time). In (β), w2 ∉ N(2) ∪ N(4), so w2 ∉ {a, b, c}. ✓
5. Class 1 (β) uses only C-edges 5w2 and 2a / 4b (cover), not C_in. ✓ Class 3 and class 4 use only K4P (K4P is itself native,
   Neon review pending).
6. Not yet done: the Lean formalization of SL, K4P, K4P′ and the class lemmas, plus the w70d abstraction tree at Δ=10 (K4D11 W70
   tree style). The (7,0) closure is now solver-free but **not Lean**.

## E23. Self-review of §N (ext43), 2026-12-01 18:58 PST
1. SL is applied with n_x counting C-neighbours in Q as well as W; SL never needed the neighbours to be in W. ✓
2. Triple pigeonhole: c(x,v) counts vertices of N_out(x) ∩ N_out(v) ⊆ N_out(v) (G-neighbours outside U), and
   |N_out(v)| ≤ 10 − deg_U(v) = cap_v. Valid for x ~ y or x ≁ y. ✓
3. Hall on lower bounds: if each of 4 sets has size ≥ its rank in sorted order, choose greedily from the smallest. ✓
   Connectors may lie in Q or W; only distinctness and adjacency are used. ✓
4. r(x,y) for an F-pair also takes c(x,y) itself (max). ✓  Consecutive U-pairs can be adjacent in G; the cycle uses no U-edge. ✓
5. Limitation: ext43 ignores Q completely, so it cannot close jobs whose bad vectors are only killed by Q-structure.

## E24. Self-review of §O (Lemma STAR, star43.py), 2026-12-01 19:01 PST
1. STAR-c/d need |N(x)∩N(y)| ≥ 3 and |N(y)∩N(z)| ≥ 4 for some ordering; asserted in star43.py: leaves ≥ 6 ⇒ c ≥ 4. ✓
2. STAR-d privacy: p ≠ p' in P, p ∈ P_x, p' ∈ P_{x'} with x ≠ x' gives a C8, and p ∈ P_y (y ≠ x) with p' ∈ P_x does too. ✓
3. Self-catch while building: rule 3 first added L-labelled neighbours as extra even when the P-rule had raised the demand to
   n_0 + |N^C(y) ∪ N^C(z)|, but L-labelled vertices can lie in N^C(y). That would double-count, so the fix is to add them only when
   the demand is Z0 alone. Also, rule 6 (mixed) needs t ≠ t'. A W-vertex can be in Z0 ∩ L0, so the rule now requires
   max(#Z0∩W, #N^C(x)∩W) ≥ 2. Both fixed before the final run; 119/119 still closed.
4. Cover sets: an actual N_R(t) contains a minimal cover; incompatibility is monotone under supersets, so testing minimal
   covers is sound. #Z0 ∩ W ≥ n_0 − #(Z,P labels); #N^C(x) ∩ W ≥ n_x − #(L,P labels), with x the largest leaf. ✓
5. Rule 5 counts each t once (Z0 and L0 − Z0 are disjoint by construction, |L0 − Z0| ≥ |L0| − |P|). t ∉ R. ✓
6. Depends on O = Q ∪ W with W-vertices C-adjacent only to U (the cell definition) and on w.l.o.g. G = G[V(C)]. ✓
7. Not Lean yet. The labelling enumeration is a decide over concrete data (allowed). STAR-c/d and rules 2–8 need graph-level
   lemmas.

## E25. Self-review of §P (gen43), 2026-12-01 ~19:20 PST
1. Vertex counts: R1 gives j + (8 − j) = 8; R2 gives 1 (t) + j + (7 − j) = 8; R3 gives 2 + j + (6 − j) = 8. The U-path
   count includes u, v and its connectors. u = v is allowed only when the U-path is the single vertex u. ✓
2. Slack: connectors must avoid the Q-path (j), plus t (and t'). Hall on the sorted (r − s) is greedy. ✓
3. Distinctness in R3: for u = v it needs #N^C(u) ∩ W ≥ 2; for u ≠ v, max ≥ 2 (a W-vertex can be in both groups). ✓
4. Minimal-set testing: an actual N_Q(t) is admissible and so contains a minimal admissible cover; every bad condition is
   upward-closed. ✓
5. Strength warning: gen43 closed 142/142 in 13 s, and also closes m = (3,3,3,3) on dense residue Q's. CP-SAT agrees that
   (3,3,3,3) and (2,2,2,2) are INFEASIBLE there (sanity2/3), so those dense Q's are really that restrictive. sanity4 found no
   case where gen43 closes and CP-SAT is feasible (144 tests, 74 feasible). This is evidence, not proof: CP-SAT is itself a
   relaxation, so a real-graph ground truth is stronger. groundtruth43.py provides one: 5900 sampled real graphs with 0 wrong closures (2900 on residue Q's). It is still sampling, not a proof. **Neon review should re-derive R1–R5 independently, and an
   independent re-implementation is advisable before any Lean work.**
6. Inputs trusted from earlier sections: the cell framework (O = Q ∪ W), the QH-open list (qfilter43b), the ext43 bad vectors
   and bounds() from ext43.py (copied verbatim into gen43.py).

## E26. Self-critique of LEAN_PLAN rev 3, 2026-12-01 ~20:03 PST (binding)
1. The reflective checker's soundness proof is the critical path and is not yet sized by any prototype. **Binding:** before
   writing check43 in full, prototype the R1 soundness lemma (Q-path + U-path ⇒ C8) in one module and measure it.
2. Kernel `decide` on a 20k-node search is unmeasured. LRATK2's experience is about 600 MiB per 400 clauses, and a search tree
   node costs several path-table lookups. **Binding:** measure the median and max vectors before planning the module split.
3. Q-enumeration (§3.5 row 1) is a real gap that the earlier plans did not name. The (4,3) argument quantifies over Q up to
   isomorphism. Lean must either enumerate iso classes or argue Q-generically, and neither exists. **This blocks
   unconditional (4,3) even with check43.** It is the same issue for the (3,4) 9-vertex list and the (2,5)/(1,6)/(0,7) geng facts.
4. The plan reuses K4D11 lemmas at Δ = 10. `lemmaQ` and `hc7_fin7` are Δ-free. `cell_gen` is not needed, because K7C
   replaces it. Check that every reused statement has Δ as a parameter or is Δ-free. Neon must confirm this per lemma.
5. Gate discipline: the gen43 cross-check by the independent agent must compare per-vector verdicts, not just totals.

## E27. Self-review of §R (LADDER), 2026-12-01 ~20:05 PST
1. Dense-freeness and C8-freeness are hereditary, and circumference ≤ 7 is inherited by subgraphs, so deletion and splitting
   are valid. ✓
2. In the cut-vertex split a + b = n + 1 the two sides share one vertex, and edges add up exactly. ✓
3. "Dense" is about C-edges, so the ladder must be applied to the C-graph component (C8-free as a subgraph of G).
   K7C then needs G[K] ⊇ C[K] with ≥ 18 edges and τ(C[K]) ≥ 3 (e_C ≥ 12). ✓
4. The D8 corollary (min degree ≤ n − 5) deletes n − 8 arbitrary vertices: the remaining 8 vertices have min degree ≥ 4. ✓
5. ladder.py prints bounds only. The (0,7) [7], 14-vertex and (2,5) 10- and 11-vertex closures are hand-checkable from the
   table. Lean needs Erdős–Gallai and pancyclicity exactly as KGLow states them; check their hypotheses (connectivity, n ≥ 3)
   per use.


## E28 (2026-12-01 20:31 PST) — R3 erratum and R5 scope (from indep43/SOUNDNESS.md)
* R3's cycle u t a…b t′ v…u needs t ≠ t′. §P did not say when that is guaranteed. Binding condition: apply R3 to (u,v)
  only if (u = v and n_u − k_u ≥ 2) or (u ≠ v and max(n_u − k_u, n_v − k_v) ≥ 2). Checked: gen43.py, genU.py, Check43.lean
  and Check43b.lean implement exactly this, so all closures stand. PROOF §P now states it.
* R5 is valid only per u (a W-vertex may serve several u). Implementations are per u. PROOF §P now states it.
* The independent re-implementation found R3 decisive (125 of 261 vectors stay open without it), so its condition
  matters, and the Lean certificate design for R3 leaves (still open, E29.3) must carry the t ≠ t′ side condition.

## E29 (2026-12-01 20:26 PST) — self-critique of the rev-4 prototype (renumbered from E28)
1. `IsC8` is my own definition; its faithfulness rests on the Mathlib bridge, which is not written. Until then r1_sound
   proves nothing about Mathlib `SimpleGraph`. Binding: the bridge module goes in the build, with a plain-Mathlib statement.
2. Kernel-decide infeasibility is measured on 3 vectors and 4 sub-splits only; the 1.5 MiB/node figure is an empirical
   slope, not a bound. It is enough to reject the route at the 1000 MiB cap, not to estimate certificate-tree cost.
3. R3 has no certificate design yet; if R3 leaves are frequent the certificate route may need R3 replaced by
   R1-style explicit witnesses (a sound strengthening only if every R3 leaf has one; must be measured).
4. The 451 MiB figure is for a trivial module; leaf-check modules will be larger and need their own measurement.

## E30 (2026-12-01 20:37 PST) — self-critique of §S (chord lemma / LADDER2)
1. CH(n) rests on chordcert.py + verifychord.py, both mine (shared nothing but the JSON format; verifychord re-derives every
   allowed-set and witness). Needs an independent re-check (a fresh agent from the §S text) before Lean, like indep43.
2. Branching completeness: a deficient v must gain a neighbour among allowed w; "first new neighbour in the listed order"
   partitions the cases. Forbidding a C8-closing edge is valid because edges are only ever added below a node.
3. Dirac form needed: 2-connected, n ≥ 3 ⇒ circumference ≥ min(n, 2δ). Check that K4D11's dirac_two_connected_cycle has
   exactly this strength (it was used for the same purpose there).
4. LADDER2 split bounds use U2 on the sides, which are C8-free and dense-free (hereditary). The cut-vertex count
   e = e(A+s) + e(B+s) is exact. The degree-≤3 step uses only vertex deletion. Values U2(n ≤ 7) are C(n,2), and 17 for
   n = 7 by dense-freeness.
5. (2,5) equality: K6·K6 needs both sides at 15 = C(6,2), i.e. complete; the cut vertex then has degree 10 ≤ Δ. ✓.
6. geng cross-check covers n ≤ 12 only (13 running); the certificate is the proof.

## E31 (2026-12-01 21:00 PST) — self-critique of §T and the ChordCheck prototype
1. §T is a C program with no certificate. Its trust level equals geng's (an exact search), but it is independent of geng and
   list-free. It is not a proof object. Its branching (include/exclude) is trivially complete; forbidding is sound because
   all witnessed properties are monotone in edges.
2. pairsearch's first Python prototype had a path-join bug (the blocked endpoint bits made every join look non-disjoint)
   that produced false NONHUB survivors. Caught by checking a survivor against pred34/networkx. The C version computes
   disjointness without the endpoint bits; its survivors match qfilter34 exactly. A dense-check bug (array overrun for
   N = 8) was fixed before the ps8 runs were relied on; the N = 9 run was unaffected, and a re-run with the fixed code is
   in progress (ps20b.out).
3. ChordCheck's `check` has no soundness proof yet. The measurement shows kernel cost only.
4. 0.6 MiB/instruction is an empirical slope from 3 points.
5. (2026-12-01 21:27 PST, erratum from indep_st) §T's "7-vertex path inside S" was ambiguous. Read literally (all path vertices in S),
   every one of the 71 graphs has an admissible pair. The intended and implemented meaning is that the ENDPOINTS are in S
   (and likewise for T); pairsearch.c line 36 checks the endpoints only. PROOF §T is reworded.

## E32 (2026-12-01 21:17 PST) — self-critique of the CH Lean build
1. The theorem is about g : Nat → Nat → Bool on 0…n−1 with my own C8free (list form). Faithfulness to Mathlib rests on the
   unwritten bridge (rev 6 (ii)). C8free quantifies over 8 distinct vertices < n with all cyclic consecutive pairs
   adjacent; that is exactly the existence of an 8-cycle subgraph.
2. hdeg counts neighbours in List.range n, so the degree is inside 0…n−1, which is the right notion for a graph on n
   vertices.
3. The certificates come from my Python, but Lean checks them, so a wrong certificate cannot pass: soundness is proved,
   not trusted.
4. The run was a CH-only build, started after the gen43 independent check agreed. The gen43/(4,3) Lean build has not
   been started.

## E33 (2026-12-01 21:21 PST) — self-critique of §U
1. QH is re-implemented in C (q43search.c). It agrees with qfilter43b on all 365 list graphs (consist.py), but has no
   independent check on non-list labelled graphs beyond the up-closure argument. The indep agent could re-derive it.
2. Up-closure needs every QH ingredient to be monotone. Ham-free (7-vertex paths) and the 6-path condition use C[Q]
   paths only: OK. Cover: OK. A: OK. Mreq is independent of Q: OK.
3. The degree-sort WLOG is applied to the final graph; degprune only removes nodes none of whose completions is sorted.
   Sound.
4. Survivors with an isolated vertex were dropped as "6-vertex Q". Correct because singletons are W-vertices, not Q.
   The 6-vertex enumeration is separate and covers all 12–15-edge sorted graphs.
5. The shape lemma (i) is hand-done. Easy, but it should go into Lean as an explicit finite case split on partitions.
6. The permutation maps send a survivor to a list entry. The closures of list entries come from gen43 etc., which are
   label-invariant statements; Lean needs a transport lemma (cell closure under graph isomorphism).

## E34 (2026-12-01 21:28 PST) — critique of LEAN_PLAN rev 7
1. 7.1 is a hard prerequisite: if a minimal Mathlib module exceeds 1000 MiB even with module+--setup, 7.2/7.3 must be
   replanned (fallback: state everything for g : Nat → Nat → Bool in core Lean and do the "Mathlib" step only as a final
   thin statement). Measure first. ✔ ordering already reflects this.
2. 7.2 M3 relabelling: Equiv.extendSubtype needs a card equality on complements; easy but fiddly. Alternative that avoids
   it: state CH for g on Nat with the cycle given as any injective list c (relabel inside core Lean by composing g with an
   explicit Nat permutation built from c). Keep as fallback.
3. 7.3 "2-connected" must match the Dirac lemma's hypothesis literally; check K4D11's statement before writing LAD. If its
   notion differs (e.g. Preconnected + no cut vertex on a Finset), adapt (b)/(d).
4. 7.3 dense-free at n = 7 base: U(7) = 17 needs "no 7-set with ≥ 18 edges", which is the hypothesis itself — fine.
5. 7.4 numbers are estimates; the per-node 1.5 MiB was for the full reflective checker without precomputed tables, so the
   module count could be lower. Must measure on one vector before committing. The 1 hard R2 leaf needs its own reason.
6. 7.5/7.6 are not Lean-ready; no modules until node counts drop.
7. Verdict: plans 7.1→7.2→7.3 survive (with the 7.1 measurement as a gate); 7.4–7.6 need measurements first.

## E35 (2026-12-01 21:39 PST): critique of the 7.2 bridge (native, Neon review pending)
1. Statement fidelity: chM and d2c are stated with Mathlib's SimpleGraph, degree and `cycleGraph k ⊑ G` (IsContained),
   the standard notions; the only non-Mathlib notion is KGLow.IsTwoConnected (card ≥ 3, connected, every vertex-deleted
   induced subgraph preconnected), which is the usual 2-connectivity. OK.
2. Trust: d2c depends on the Woodall dossier's Dirac proof through a snapshot of its oleans built by another line. The
   axiom check is transitive, so a broken upstream would show up only if it used sorry; a stale snapshot is harmless as
   long as the snapshot itself type-checks (it did, since D2C compiled against it). To reproduce from scratch one must
   build KGLow.Woodall_Dirac's closure first. Recorded, not a soundness gap.
3. gOf is noncomputable (classical); that is fine because the certificates take g as a variable and are checked by
   decide only on the concrete certificate data, never on g.
4. Not covered yet: LADDER2/3 (7.3) and the consequences (0,7), (1,6), (2,5)-uniqueness as Lean statements.

## E36 (2026-12-01 21:43 PST): doc glitches from indep_rest/VERDICT.md (no soundness gaps found)
1. §M class 5: the SL bound on {0,4} was garbled. Correct: ≥ 8 if ≤ 2 C-neighbours of 0 miss N(4); ≥ 6 if ≤ 2
   C-neighbours of 4 miss N(0); the proof needs only 6. Fixed, with SL stated by explicit sides instead of A/B.
2. §M class 1: A/B roles swapped. Fixed: "≤ 2 C-neighbours of x miss N(5)" gives ≥ 6 common; "≤ 2 C-neighbours of 5 miss
   N(x)" with n_5 ≥ 3 gives ≥ 1 common. The (β) step rewritten the same way. Logic unchanged.
3. §T endpoint wording (E31 item 5) and §P R3 distinctness condition (E28) were already fixed.
4. §U: the audit confirms the Q-list is all 365 connected 6/7-vertex graphs with 12–17 edges, so completeness is trivial;
   §U search kept only as a cross-check, no further work.
5. Audit also confirmed K7C, the §D 13-cell list, §M, K4P/K4P′ and §D (2,5).

## E37 (2026-12-01 21:47 PST): critique of the ladder build (native, Neon review pending)
1. Fidelity of hypotheses: "dense-free" is stated as every 7-set spanning ≤ 17 edges in G (edgeFinset of G.induce T),
   for all T in the vertex type. In the application G is H − U (or its component), where K7C gives exactly this. OK.
2. The bound is stated as 2e ≤ P with P = 2U, and P is a concrete table. cor13/cor1415/k6k6 give the numbers used in §S
   (36 < 40, 49 < 50, K6·K6 at 30) directly. The table values were cross-checked against exterior/ladder2.out (U2(8..13) =
   20, 23, 26, 30, 33, 36).
3. decide is used only on chk2/chk3/chkD/chkC (Bool tables over Nat < 14) and on P 6 = 30. No graph is inside decide.
4. Proof route is LADDER2 restricted to n ≤ 13 (D2C up to 13) plus min-degree deletion at 14, 15, which matches the
   indep_st remark that LADDER3 needs neither pancyclicity nor Erdős–Gallai.
5. The cut-vertex case needs v on both sides: implemented by inserting v into both parts of the split of S − v; the edge
   condition handles edges at v explicitly. The disconnected case uses disjoint parts. Both are checked by Lean.
6. Not formal yet: the §R step from each cell to "e(H − U) ≥ 50/40/30 on 14–15/13/11 vertices", and K7C itself.

## E38 (2026-12-01 21:51 PST): doc fixes from indep_rest/VERDICT2.md
VERDICT2 independently confirms (6,0), (6,1), (5,0), (5,1), (5,2) e_out ≤ 7, wud, QH (1,237 and 78 closures, exactly), Hub′
and §C (3,4)[2,2]. Fixes: (1) Lemma Q restated for Δ = 10 as PROOF §V (was only cited from K4D11 §9). (2) §B: "(6,1) F = K4+2K1"
→ "G[U] = K4+2K1". (3) §E: "bad 2" and "bad 8" count labelled vectors. (4) §H/§J: the 1,470 (4,3) jobs are 1,438 with a
connected 7-vertex Q plus 32 others (26 six-vertex Q, 6 disconnected 8-vertex); QH's 1,237 closures are all 7-vertex jobs.

## E39 (2026-12-01 21:56 PST): Lemma Q at Δ = 10 (indep_rest/VERDICT3.md)
1. Lemma Q itself is Δ-free and sound (VERDICT3 re-derived it and ran an exhaustive core check, ~1.95 M cases, 0 failures).
2. The (5,2) e_out 8–10 **cell closure** needed a Δ = 10 adaptation: slack Σσ ≤ |F| (not |F| − 2); threshold |F| ≤ 3;
   the |F| ≥ 4 single-low-vertex argument; a new argument for the matching sub-case (iii), where K4D11's "n ≤ 5 costs ≥ 5" is
   false at Δ = 10 (cost 1 + d_F). Written into PROOF §V.
3. Our check q52_reduce_d10.py was already correct for Δ = 10 (caps 6 + d_F, need 30 + |F|, sdr_cycle covers (iii)): re-run
   gives 16,060 vectors, bad 0. But the **stored .out was stale** (bad 28, from before sdr_cycle): the PROOF's "bad 0" was
   not backed by the saved output. Regenerated; old output kept. Lesson: regenerate .out files in the same commit as .py edits.
4. "(5,255 vectors)" is the Δ = 11 count and is not used in K4D10.

## E40 (2026-12-01 22:09 PST): rev 11 critique
1. rebuild_all.sh is the real durability fix (tested end to end); the KGLow snapshot is no longer a single point of failure.
2. k4sl's hypothesis "all X-sets have size ≥ 5" is stronger than K4P needs (R ≥ 3) but holds in every use (n ≥ 7 or at cap
   with n_v ≥ 9); the min(|X_i| − 2, |X_v| − 2) sum is exactly the SL⁺ bound used in the text.
3. §T: a 4.7 % cut from the dense leaf bound shows the node count is dominated by symmetric labelled branches, not by weak
   leaves. Any Lean §T needs symmetry handling in the proof itself; recorded as a dead end for the current approach.

## E41 (2026-12-01 22:22 PST): critique of the Lemma Q formalization (native, Neon review pending)
1. Trust base: `pchk_top` is proved, so the only computation is kernel evaluation of `pchk` on the 150 concrete trees. No
   decide over graphs. The transport (LQPath) is a proved theorem, not a check.
2. The Lean statement is weaker in its hypotheses than §V (no Δ, no hypothesis on C-edges at W), so it covers §V's use.
3. What the cell-level use still needs (not yet Lean): that the Σσ ≤ |F| reduction produces a 2-path x–y–z with n_x, n_z ≥ 3
   (cases (i)–(ii) by hand; (iii) and e = 1, 2 by the finite check). Lemma Q itself is closed.
4. (PH) in §V is stated but not used by Lemma Q; Lean confirms (H) alone suffices for j = 3.

## E42 (2026-12-01 22:25 PST): critique of classes 1 and 5 in Lean (native, Neon review pending)
1. The Lean hypotheses are lower bounds (|X_x| ≥ m_x), so they cover every vector dominating the class representative.
   That is the downward-closure use in §M.
2. Gap still open: that the 13 open vectors fall into exactly these five shapes, with vertex labels matching the Lean
   hypotheses, is computational (w70d.py + hand70_check.py). The class lemmas are only the per-shape closure.
3. Class 1 (β) text in §M is correct but over-argued (n_5 = 3 not needed). Recorded in §M's Lean note.

## E43 (2026-12-01 22:35 PST): critique of K7C in Lean (native, Neon review pending)
1. Statement check: §A asks Δ ≥ 7; the Lean proof needs only Δ ≥ 6 (c_out ≤ Δ − g_K uses no slack). τ ≥ 3 is encoded as "every
   set of ≤ 2 vertices misses some C-edge with both ends in K", the form (ii) uses.
2. The combine step trusts only `simp only` rewriting with proved part theorems. The parts are kernel checks at explicit (A, F).
   No new trust beyond `pchk_sound`.
3. Still computational: the §A corollary use (which 7-sets have ≥ 18 C-edges) is a hand step in the cell arguments, not Lean.

## E44 (2026-12-01 23:05 PST): critique of the gen43 certificate prototype (native, Neon review pending)
1. The trust base is unchanged: Check43b definitions (copied verbatim, diff-checked), the proved `chk_sound`/`recL_cons`, and
   kernel evaluation on literals. The Python mirror (gen43cert/ctx.py) is untrusted. Lean re-derives ctxLit from mkCtx.
2. `check43 = false` is only a statement about the Bool search. Its meaning for graphs depends on the not-yet-written soundness
   theorem. Check43b also has to match gen43.py; indep43 agreement covers gen43.py, not the Lean port. The port's agreement
   with gen43.py on all 261 vectors should be checked by the Python mirror before scaling. Done 2026-12-01 23:08 PST:
   gen43cert/mirror_all.py closes 261/261 vectors gen43.py closes (271,264 nodes, 98,995 leaves, 261 full leaves). This is
   still Python vs Python; the Lean side checks every certificate and ctxLit itself, so a mirror bug can only make a
   certificate fail in Lean, not a false theorem.
3. Environmental "INTERNAL PANIC: out of memory" at ~240 MiB came and went (box commit pressure, heuristic overcommit).
   Retries are logged; it is not a cap breach.

## E45 (2026-12-01 23:47 PST): critique of check43_sound (native, Neon review pending)
1. Faithfulness of `Hyp`. It needs C[Q] = cq exactly (iff) and G[U] = K4 − F exactly. Both hold in the cell setting:
   Q is a C-component's vertex set and U is the cell's K4 − F. n ≥ m is the downward-closure direction, as in §P.
   W is not assumed C-isolated from Q (weaker hypothesis, stronger theorem).
2. Concrete side conditions (cq pairs < q; dF F v = #F-neighbours) are discharged per vector by decide on literals.
   They are data checks, not graph decides.
3. What is not covered: that every (4,3) cell of a counterexample produces one of the 261 (q, cq, F, m) with `Hyp`.
   That rests on §U (Q-list), §J/§N/§O and the cell decomposition, which are Python and independent-agent checked, not Lean.
4. Risk check: the statement was written before the proof, and the proof needed no change of hypotheses. The only
   additions were well-formedness facts about the literals.

## Neon peer review of PR #269 (NEON_REVIEW_269.md, Gemini 4 Neon xhigh, 2026-12-02 23:40 PST): errata and status
Verdict ACCEPT-AFTER-FIXES; 0 BLOCKING. Statements, math, certificate soundness and axiom hygiene PASS (0 forbidden tokens in 7,917
files, no graph-level decide). Findings (N = Neon) and what was done (2026-12-02/03, native):
- N1 (MAJOR-1) scratch rebuild after the E1-E10 fixes and K4D10F.C43 not yet complete. -> CLOSED 2026-12-03 03:05 PST (native).
  lean/rebuild_scratch.sh ran rebuild_all.sh unattended from empty olean dirs on a `git archive` copy (/tmp/K4D10V7S). It was
  resumed after the K4D10G.Cert OOM panic (now retried) and after the 1001 MiB MainC stop (now C43). It reached ALL_DONE, exit 0, at
  cdb14ca (02:45). A RESUME pass with the final scripts at 77ad6e0 (no Lean source changes since cdb14ca) also exited 0, with every
  module skipped, so the final control flow is exercised. The comparison found 36,910 artifacts, 36,892 identical at first. The
  18 that differed were shipped K4D10X.T92-T107 (+T101p/T103p/T104p). These were stale: compiled at 06:0x, before the T91p/T98p
  split, so their stored import closure lacked T91p/T98p (6 bytes each; sources unchanged; every downstream olean identical).
  They were recompiled in the shipped tree in assembly order (v7fix/refresh_stale18.sh, all rc=0, ≤ 990 MiB). The result is
  36,910/36,910 byte-identical. Final K4D10Z.Thm axioms are [propext, Classical.choice, Quot.sound] for le_d10, le_maxDegree_d10
  and le_fin_d10 (and big34_9_holds). Scratch peak 999 MiB (K4D10X.T94; next T13 996, W.P5_181 992); no module over the cap.
- N2 (MAJOR-2) (4,3) bridge regeneration not runnable from the PR: qlist/ not synced; gen_jobs.py crashed without gen43cert/jobs/.
  -> FIXED: gen_jobs.py creates jobs/; sync_pr.sh copies qlist/ and qlist/tree/ sources/data and big9/*.tsv.
- N3 (MAJOR-3) rebuild_all.sh did not check K4D10S.ChordSound's rc; display rg could abort under set -e. -> FIXED (rc check, `|| true`);
  c.sh/cK.sh document that the module result is the final "rc=N" line (exit status stays 0 so callers can print the log tail).
- N4 (MAJOR-4) gen9lean.py/gensurv.py --install hardcoded /workspace paths; b9all.sh lacked Sound/Chk/Root, ignored failures; big9
  README stale. -> FIXED: --install is relative to the script; b9all.sh builds Sound, Chk, Root, parts, Roots, Surv with STOP=1
  RESUME=1 and set -e; README documents --out/--install. Regeneration re-checked byte-identical.
- N5 (MAJOR-5) README/PROOF self-contradictory "not yet unconditional" text. -> FIXED: current status banner; stale clauses marked
  historical; assembly count 1,475 via rebuild_asm.sh; PROOF header notes it is superseded by K4D10Z.Thm.
- N6 (MINOR-1) build_vec.sh skipped by olean mtime and double-retried. -> FIXED: calls c.sh directly (RESUME and retries in c.sh).
- N7 (MINOR-2) hardcoded /workspace/research/STRC6/k4d10 and box paths. -> ACCEPTED/DOCUMENTED: the supported way to rebuild
  elsewhere on this box is lean/rebuild_scratch.sh (private mount namespace); external prerequisites (KGen oleans /tmp/KGEN from
  STRC6/kgen, Mathlib via lean/notes/mlp.txt, memacct gate, runner) are listed in README.
- N8 (MINOR-3) KGLow sentinel checked only Woodall_Dirac; b9c.sh cap hardcoded. -> FIXED (all three sentinels; ${CAP:-1000}).
- N9 (MINOR-4) prose: PROOF §A K7C step (iv) assumes M ≠ ∅ (M = ∅ is covered by step (iii)); §J Hub′ case split can be simplified;
  SurvF proves facts for three hubs while Bridge uses hub 0 only; "3,945" V files = 3,944 .lean + V_LIST.txt; dead line in
  gen9lean.py; builds_1202.tsv has 6 earlier test rows (K4D10Z.X.*). -> FIXED: count and dead line; noted here for the prose
  points (the Lean proofs K4D10M.K7.k7c and K4D10Z.Br.big34_9_of are authoritative; the Bridge docstring is left unchanged to keep
  the shipped olean); the 6 test rows in builds_1202.tsv are prototype measurements, not part of the certificate.
