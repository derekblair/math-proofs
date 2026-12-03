# LRATK2 feasibility test (native, Neon review pending), 2026-12-01 PST

## 1. Checker axioms (verified)
LRATK2 sources (Basic/Checker/Sound, 1,615 lines) were copied sha-identical from /workspace/research/LRATK/LRATK2 into
lean/src/LRATK2 and built fresh (Lean v4.33.1, core only, run_low_lean_candidate_v3.sh through lean/c.sh; Sound 505 MiB).
`#print axioms` output: check_sound, checkFinal_sound, checkChunk_sound, checkChunkAdds_sound, dbSound_of_core,
dbSound_of_optConcat, dbSound_insertShard, dbSound_of_isSubset all give **[propext, Quot.sound]**; dbSound_node uses no
axioms. Hygiene grep (sorry/admit/native_decide/+native/ofReduceBool/implemented_by/extern/unsafe): none.
The semantics are honest: CNF.Unsat F := ¬∃ σ : Nat → Bool, ∀ c ∈ F, c.any (lit true under σ) (Basic.lean).

## 2. Graph-level CNF test: "every 8-vertex graph with ≥ 23 edges contains a C8" (ex(8,C8) = 22, the base of the geng facts)
- lrat/gen_exc8.py 8 23: 28 edge variables, 2,520 C8 clauses (one per Hamilton cycle of K8, ¬e1 ∨ … ∨ ¬e8), plus a pysat
  sequential counter for "≥ 23 edges": 143 variables and 2,768 clauses in total.
- CaDiCaL (sms build) gives UNSAT plus a 2,225-line LRAT; cake_lpr says **s VERIFIED UNSAT**.
- gen_lratk2.py (sharded, 24 chunks, CNF parts of 400 clauses, shard-db-threshold 400) produces 113 modules (1.7 MB): core
  1,484 clauses, 1,740 RUP steps, 42,789 hints.
- Build (lean/build_n8c.tsv): **113 of 113 rc = 0, max VmHWM 865 MiB (Chunk_0)**; every module ≤ 1000 MiB (the leaf cap does not apply: no case tree).
  `K4D10LR.ExC8N8.unsat : cnf.Unsat` has axioms **[propext, Quot.sound]**.
- Tamper test: corrupting one packed word in Chunk_5 makes the kernel `decide` report `checkChunkAdds … = true` false.
- Generator findings:
  - The unsharded DB0_Proof emits `ClauseDB.beq fuel` but `Trie4.ofOptList fuel` builds depth fuel + 1, so the beq always
    fails. This is a completeness bug only. With the patch (beq 7) it checks, but at 1058 MiB (over the cap).
  - The 4096-clause CNF part used 1514 MiB. 400-clause parts use about 600 MiB. Use sharded DB0 (threshold 400).

## 3. Scaling: dead end for the geng facts by plain CNF
- n = 9, k = 25 (ex(9,C8) = 24): 23,244 clauses; LRAT 169,030 lines (22.5 MB); trimmed core 22,262 clauses, 2.32 M hints
  → 2,631 Lean files and 332 MB of source. That is roughly 25× the n = 8 build, about 10 h or more under the one-Lean rule.
- The geng facts need n = 13–14 (ex(13,C8) = 42 and the 14-vertex ≥ 44 fact). Without symmetry breaking the C8 clause
  count alone is C(14,8)·2520 ≈ 7.6 M, so a plain CNF is hopeless. Symmetry breaking (SMS) does not emit plain LRAT for its
  minimality checks, and a symmetry-breaking bridge would need its own Lean proof. **Dead end for the geng exterior facts
  via plain graph-level CNF.**

## 4. What this does and does not unlock
- Unlocked: the kernel LRAT layer itself (standard axioms, within the caps) for CNFs up to a few thousand clauses with
  about 40k hints, split into about 100 modules.
- Not unlocked: the solver-only cells. (a) The (4,3) and (7,0) residues are typecp2 type-count models, not graph-level CNFs.
  A faithful graph-level model has up to about 50 vertices (U, Q and up to 40 W-vertices), far beyond any C8 CNF. A
  count-level CNF needs a Lean bridge that formalizes typecp2's soundness (Hall conditions on connector C8s, the sharp lemma,
  cover facts) plus unary/PB encodings: a multi-day formalization. (b) The geng facts: §3.
- Also missing for even the n = 8 test: the Lean bridge "SimpleGraph (Fin 8) with ≥ 23 edges and no C8 ⇒ σ satisfies
  cnf" (edge-variable map, the 2,520-cycle clause list as a kernel-checked generated list, and the sequential-counter aux
  assignment). Not written. Estimate 1–2 days, including Mathlib-import memory checks.
