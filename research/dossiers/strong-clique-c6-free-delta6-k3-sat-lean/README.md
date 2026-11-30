# C₆-free graphs with maximum degree ≤ 6 have strong clique number ≤ 20, sharp (Lean, conditional on 392 certified-UNSAT CNFs)

**Status:** `[PROVED, CONDITIONAL ON CHECKED SAT CERTIFICATES]`, the same pattern as PR #152 (Δ ≤ 5).
- **In Lean:** Lean 4 v4.33.1 and Mathlib `0df444a3` prove the bound **assuming every one of 392 explicit leaf CNFs is
  unsatisfiable**. That assumption is an explicit hypothesis of the headline theorem. Axioms are within {propext,
  Classical.choice, Quot.sound}, with no `sorry`, `native_decide` or custom axioms. The package has 82 compiled modules plus 36
  emitter scripts, about 19,400 lines.
- **Outside Lean:** the 392 CNFs are unsatisfiable. CaDiCaL 2.1.3 produced a binary LRAT proof for each one, and every proof
  was accepted by `cake_lpr`, a proof checker verified in HOL4/CakeML. This step is **not** checked inside Lean.
- **Not part of the Lean proof:** sharpness, which is a separate unconditional theorem.

This PR is stacked on #214 (and so on #210, #208, #204 and #188) to keep the series in order. The Δ = 6 package itself imports
only Mathlib; it does not depend on those PRs' Lean code.

## What is proved

In namespace `D6` (`lean/D6/SoundnessC6_D6_Mathlib.lean`). The elaborated statements are in `audit/BUILD_REPORT.md` §2.

- `c6free_strong_clique_bound_deg6_mathlib`: assume `hUNSAT : ∀ leaf ∈ leavesD6List, ∀ σ, evalCNF σ (cnfD6 leaf) = false`.
  Let `G : SimpleGraph (Fin N)` with `G.maxDegree ≤ 6` and no `Walk.IsCycle` of length 6 (chords allowed). Let `C` be a
  `Finset (Sym2 (Fin N))` of edges of `G` that are pairwise at `G.lineGraph.edist ≤ 2`. Then `C.card ≤ 20`.
  Apart from `hUNSAT`, the statement uses Mathlib notions only.
- `hairyK5_d6_sharpness` (**unconditional**, no SAT hypothesis): the hairy K₅ (K₅ with two pendant edges at each vertex, 15
  vertices) has maximum degree 6, is C₆-free, and has a strong clique of 20 edges. So 20 = 5Δ − 10 is attained at Δ = 6.
- Supporting declarations, all with standard axioms:
  - `leavesD6List_covered`: every possible counterexample falls into some leaf.
  - `c6free_6_21_implies_cases_sat`: a counterexample makes some leaf CNF satisfiable.
  - `cnfD6List_valid`, `leavesD6List_length` (= 392) and `leavesD6Id_nodup`.
- The verbatim `#print axioms` output is in `lean/axioms.out`.

## Exactly what is trusted for the unconditional Δ = 6 claim

1. The Lean kernel, for the conditional theorem.
2. The Lean `#eval` DIMACS writer (`EmitCore_D6.lean` and `EmitC6_D6_s01..s36.lean`). It turns the Lean objects `cnfD6 leaf`
   into the 392 `.cnf` files. It runs as compiled code, so it is not kernel-checked. Two separate tools agree with it byte for
   byte on all 392 files: an independent Python serializer and DIMACS audit (`tools/d6_serializer.py`) and three rebuilds (build,
   verifier, submitter). The sha256 of every file is in `certs/LRAT_MANIFEST.tsv`.
3. `cake_lpr`, for UNSAT of each `.cnf` against its LRAT proof. CaDiCaL itself is not trusted.

What this means:
- The Δ = 6 result is a **machine-checked proof modulo a verified external SAT-certificate check**, not a pure-Lean proof.
- The gap between "Lean proves `hUNSAT → bound`" and "the bound holds" is closed by items 2 and 3 above, not by Lean.

## What this means for k = 3 overall

The conjectured bound (2k − 1)(Δ − k + 1) = 5Δ − 10 for C₆-free graphs, across this series of PRs:

| Δ | Status | PR |
|---|---|---|
| ≥ 7 | Pure Lean, unconditional | #214, building on #210, #208, #204 and #188 |
| 6 | Lean, conditional on 392 CNFs that `cake_lpr` certifies UNSAT | **this PR** |
| 5 | Lean, conditional on certified-UNSAT CNFs | #152 |
| 4 | **False**: a C₆-free graph with Δ = 4 has a strong clique of 11 > 10 edges | #185 |
| ≤ 3 | False | K₄ (Δ = 3) is C₆-free, and its 6 edges form a strong clique, 6 > 5 |

So, for k = 3, the bound holds for every Δ ≥ 5, sharp in each case (hairy K₅). The Δ ∈ {5, 6} part rests on verified SAT
certificates checked outside Lean. It fails for every Δ ≤ 4. A fully kernel-checked proof for Δ ∈ {5, 6} would need either an
analytic argument (the Δ ≥ 7 argument fails at Δ = 6; see #214) or checking the LRAT proofs inside Lean. Neither is attempted
here. Nothing is claimed for k ≥ 4.

## How the encoding works

`proof/PLAN_D6_v2.md` describes the design, which mirrors #152 at Δ = 5.
1. By corrected CCKP Lemma 4.3 and a reduction, a counterexample (Δ ≤ 6, C₆-free, strong clique of 21 edges) gives a sorted
   "reduced witness".
2. Analytic Lean lemmas (`Core.*`, `BoundsD6`, `E2Bounds_*`, `ProfileSortD6_*`) cut the parameter space to 73 cells and 392
   leaves.
3. Each leaf becomes a CNF: a base encoding, plus CEGAR-found C₆-pattern cuts stored in Lean (`CutsD6_*`, at most 400 cuts per
   module). Lean proves that a witness in a leaf satisfies that leaf's CNF (`BridgeD6_*`, `SoundnessC6_D6_*`).

## How it was checked

- **Plan:**
  - Plan v1 and a fresh adversarial critique (`proof/CRITIQUE_D6.md`: READY-AFTER-FIXES) were followed by plan v2.
  - A second fresh check (`proof/PLAN_D6_v2_CHECK.md`) raised 3 major and 4 minor fixes, applied as binding errata
    (`proof/PLAN_D6_v2_ERRATA.md`).
- **Runner:** the SAT/LRAT job runner was reviewed twice before use (`audit/RUNNER_REVIEW.md`, `RUNNER_REVIEW2.md`).
- **Pilot** (`audit/PILOT_REPORT.md`):
  - 5 satisfiable control CNFs. Their models were decoded and checked as genuine C₆-free witnesses, so the encoding is not
    vacuous.
  - 13 UNSAT leaves, each LRAT- and `cake_lpr`-checked.
- **Build** (`audit/BUILD_REPORT.md`):
  - 392/392 LRAT proofs `s VERIFIED UNSAT`.
  - An independent Totalizer re-encoding, also certified.
  - A cold rebuild and 10/10 tamper tests rejected.
- **Independent verification** (`audit/VERIFY_D6.md`, verdict **PASS**):
  - from-scratch rebuild of all 82 modules;
  - re-emission of all 392 CNFs (byte-identical) and re-check of all 392 proofs with `cake_lpr`;
  - axioms and a hygiene scan;
  - side-by-side statement fidelity, including that the covered leaf list is exactly the emitted one;
  - 5 tamper tests (20 → 19, degree 6 → 7, a dropped leaf, a flipped clause, `sorry`), all rejected or flagged.
- **Submitting session's rebuild** (`audit/REBUILD_SUBMITTER.md`):
  - 82/82 modules and 392/392 CNFs byte-identical;
  - 392/392 `s VERIFIED UNSAT` from the 392 `.lrat.xz` proofs.
  - 80/82 `.olean` hashes identical to the build. The other 2 come from linter warnings that embed the source path, and their
    declarations are identical.
- **Memory** (all memory figures in this dossier are MiB, 1 MiB = 1,048,576 bytes, read from the kernel's VmHWM in kB ÷ 1024; e.g. 996 MiB ≈ 1,044 MB): every Lean process stayed under 1000 MiB total VmRSS. The peak was 996 MiB during build iterations, 931 to 943
  MiB in the three rebuilds.

## Not in git

- The 392 LRAT proofs (57 MiB as `.lrat.xz`, 145 MiB raw) are not committed. `certs/LRAT_MANIFEST.tsv` lists, for every leaf,
  the CNF sha256 and the LRAT and `.lrat.xz` sizes and sha256.
- To regenerate the proofs: re-emit the CNFs (below), then for each leaf run
  `cadical -q --lrat=true --binary=true <leaf>.cnf <leaf>.lrat`, then `cake_lpr <leaf>.cnf <leaf>.lrat`. Accept only if the
  output ends in `s VERIFIED UNSAT`, because `cake_lpr` also exits 0 when it rejects. A regenerated LRAT can differ from the
  manifest hash, but it must still verify.

## Reproduce

Run `python3 lean/replay_d6.py --lean <lean v4.33.1> --mathlib-path "<lake env printenv LEAN_PATH>" --src lean --out <empty dir>
--manifest certs/LRAT_MANIFEST.tsv [--lrat-xz-dir <dir> --cake <cake_lpr>]`, with Mathlib pinned to `lean/MATHLIB-REVISION.txt`.
It does the following:
1. compiles the 82 `module` files in import order, using `--setup` JSON from `lean/gen_setup.py`;
2. runs the 36 emitters;
3. checks every CNF hash against the manifest;
4. optionally re-checks every LRAT proof;
5. writes the `#print axioms` output.

The scripts in `tools/` are the build's drivers. They are kept for transparency, but they hard-code the build machine's paths,
and `audit/run_low_d6.sh` is that machine's memory-gated job runner.

## Prior work

A fresh search on 2026-11-30 (`audit/PRIOR_WORK.md`) covered the whole k = 3, Δ ≥ 5 result and any general-k large-Δ
statements. It used web search, arXiv abstract search, and OpenAlex forward citations of CvBKP and CCKP (all titles inspected).
- Conjecture 7 of CvBKP (ω′₂ ≤ (2k − 1)(Δ − k + 1) for C₂ₖ-free graphs) is still described as open everywhere found. No proof
  was found for any k ≥ 3 or any range of Δ, including large Δ.
- The best published C₆-free bounds found are still 10k²(Δ − 1) (CvBKP) and (2k − 1)Δ + (2k − 1)² (CCKP).
- No formalization of strong-clique bounds in any proof assistant was found.
- To our knowledge, the k = 3, Δ ≥ 5 result is new: Δ ≥ 7 unconditional in Lean (#214), and Δ = 5, 6 conditional on
  certified-UNSAT CNFs (#152 and this PR).
- On making Δ = 5, 6 unconditional: Lean has its own verified LRAT checker (used by `bv_decide`). For proofs of this size it
  runs as compiled code, and its result is accepted through an axiom, so it would replace trust in `cake_lpr` with trust in the
  Lean compiler rather than give a kernel-only proof.
- Caveats: Google Scholar, MathSciNet and zbMATH were not used, paywalled journal versions were not read, and OpenAlex coverage
  is incomplete.
