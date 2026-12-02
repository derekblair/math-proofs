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
