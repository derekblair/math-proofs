# LD10 Build Report

## 1. Environment & Toolchain
- **Lean binary:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`
- **Flags:** `-j1 -M 3000 -s 65536 -R /workspace/research/STRC6/ld10/src`
- **Runner:** `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`mode=relaxed`, `cap=750MB`)
- **`LEAN_PATH`:** `$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10`
- **Upstream `CCKP43` checksum check (`sha256sum -c HASHES.sha256`):** all 8 entries `OK` (result independently verified in `audit/VERIFY_1B.md` via `sha256sum -c`; the earlier build report records the check as run in the historical `/workspace/research/STRC6/` run — all 7 `.olean` files in `/tmp/cckp43/CCKP43/` match `cckp43/BUILD_REPORT.md`; the committed `replay.sh` does not run this check, it rebuilds all 7 `.olean` files unconditionally)
- **Upstream `LD3` checksum check (`sha256sum -c HASHES.sha256`):** all 10 entries `OK` (result independently verified in `audit/VERIFY_1B.md` via `sha256sum -c`; the earlier build report records the check as run in the historical `/workspace/research/STRC6/` run — all 10 `.olean` files in `/tmp/ld3/LD3/` match `ld3/BUILD_REPORT.md` byte-for-byte; the committed `replay.sh` does not run this check, it rebuilds all 10 `.olean` files unconditionally)
- **Replay script:** [`replay.sh`](../lean/replay.sh) (executed cleanly from empty `/tmp/ld10/` on `2026-11-29 16:38:30–16:38:53 PST`; total elapsed `23s`, sum of module Lean times `22s`)

## 2. Per-Module Build Results (Clean Sequential Replay)

| Module | Source Path | LOC | Exit Code | Errors / Warnings | Lean Time | Peak Anon+Shmem | `.olean` Size (bytes) |
| :--- | :--- | ---: | ---: | :---: | ---: | ---: | ---: |
| `LD10.CaseU4_K3` | `src/LD10/CaseU4_K3.lean` | 999 | 0 | 0 / 0 | 6s | 232 MB | 2,398,464 |
| `LD10.CaseU4_D10` | `src/LD10/CaseU4_D10.lean` | 273 | 0 | 0 / 0 | 3s | 180 MB | 1,328,368 |
| `LD10.CaseU5_SumBound` | `src/LD10/CaseU5_SumBound.lean` | 193 | 0 | 0 / 0 | 2s | 169 MB | 753,840 |
| `LD10.CaseU5_Algebra_D10` | `src/LD10/CaseU5_Algebra_D10.lean` | 447 | 0 | 0 / 0 | 6s | 246 MB | 2,508,952 |
| `LD10.Main` | `src/LD10/Main.lean` | 96 | 0 | 0 / 0 | 1s | 139 MB | 180,368 |
| `LD10.Sanity` | `src/LD10/Sanity.lean` | 395 | 0 | 0 / 0 | 4s | 188 MB | 1,252,696 |
| **Total / Max** | — | **2,403** | **0** | **0 / 0** | **22s** | **246 MB** | — |

### Output `.olean` SHA-256 Checksums (`/tmp/ld10/LD10/`)
```text
d260631b7f8ace5fd21cc1e11ff7b037d784138712db2fc5e19fd7aff7c52389  /tmp/ld10/LD10/CaseU4_D10.olean
2a7f7eda942d26de16d0375d699470e77ad1311bf9d469f3fdd5b0cae0edde89  /tmp/ld10/LD10/CaseU4_K3.olean
3bbec85ac6f86977405701f7c35e7f94499c7e87b80aff57e0ea55417615a112  /tmp/ld10/LD10/CaseU5_Algebra_D10.olean
d4b0e0252f4f777af00a260146e9c65401dc729aaa82e7da101f87b8a231a36a  /tmp/ld10/LD10/CaseU5_SumBound.olean
62c55650a089de1a2d0fdab91c0f60da45451710796e8927afe1d760a2a45b04  /tmp/ld10/LD10/Main.olean
4e832e5560464194cf081d91d7fae223552a439284a43277133d19c3d20dcc36  /tmp/ld10/LD10/Sanity.olean
```

## 3. Verbatim `#print axioms` Output
Captured directly after the clean `replay.sh` build across all new-lemma, headline, and sharpness/anti-vacuity declarations (via `Main.lean`, `Sanity.lean`, and post-replay `AuditReport.lean`):
```text
'LD10.exists_unique_comp_k3_or_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u4_k3_claimA_nonempty_C0_nbr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u4_k3_claimB_unique_C0_nbr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u4_k3_claimC_Uge2_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u4_k3_claimD_pair_distinct_C0_nbrs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u4_k3_claimD_card_le_two_and_other_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.case_U_eq_4_k3_killer' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.case_U_eq_4_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.exists_two_min_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.nonEdgeCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u5_compl_nbr_sum_bound_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u5_subcase_B_card_one_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u5_subcase_B_card_ge_two_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.case_U_eq_5_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.c6free_strongClique_le_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.c6free_strongClique_le_maxDegree_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.c6free_strongClique_le_fin_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.hairyK5Delta_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.hairyK5Delta10_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.empty_graph_nonvacuity_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.k3_killer_nonvacuity_d7' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All 21 declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

## 4. Elaborated Headline & Sharpness Statements (`LD10/Main.lean` & `LD10/Sanity.lean`)
Verbatim `#check @...` output from Lean `v4.33.1`:
```lean
@LD10.c6free_strongClique_le_d10 : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj]
  {Δ : ℕ},
  10 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 V)),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 5 * Δ - 10

@LD10.c6free_strongClique_le_maxDegree_d10 : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj],
  10 ≤ G.maxDegree →
    (¬∃ u p, p.IsCycle ∧ p.length = 6) →
      ∀ (C : Finset (Sym2 V)),
        (∀ e ∈ C, e ∈ G.edgeSet) →
          (∀ e₁ ∈ C,
              ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
            C.card ≤ 5 * G.maxDegree - 10

@LD10.c6free_strongClique_le_fin_d10 : ∀ {N Δ : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
  10 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 (Fin N))),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 5 * Δ - 10
```
Sharpness & anti-vacuity signatures (`LD10/Sanity.lean`):
```lean
LD10.hairyK5Delta_sharp : ∀ (Δ : ℕ),
  10 ≤ Δ →
    (LD10.hairyK5Delta Δ).maxDegree = Δ ∧
      (¬∃ u p, p.IsCycle ∧ p.length = 6) ∧
        (∀ e ∈ LD10.hairyK5DeltaEdges Δ, e ∈ (LD10.hairyK5Delta Δ).edgeSet) ∧
          (∀ e₁ ∈ LD10.hairyK5DeltaEdges Δ,
              ∀ e₂ ∈ LD10.hairyK5DeltaEdges Δ,
                ∀ (he₁ : e₁ ∈ (LD10.hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (LD10.hairyK5Delta Δ).edgeSet),
                  (LD10.hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
            (LD10.hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
              (LD10.hairyK5DeltaEdges Δ).card ≤ 5 * (LD10.hairyK5Delta Δ).maxDegree - 10

LD10.hairyK5Delta10_concrete : (LD10.hairyK5Delta 10).maxDegree = 10 ∧
  (LD10.hairyK5DeltaEdges 10).card = 40 ∧ (LD10.hairyK5DeltaEdges 10).card ≤ 5 * (LD10.hairyK5Delta 10).maxDegree - 10

LD10.empty_graph_nonvacuity_d10 : ⊥.maxDegree ≤ 10 ∧ ∅.card ≤ 5 * 10 - 10

LD10.k3_killer_nonvacuity_d7 : have S := {s(4, 5), s(5, 6), s(6, 4)};
LD3.IsC6Free LD10.k3Witness ∧ CCKP43.IsStrongCliqueSet LD10.k3Witness S ∧ S.card ≤ 5 * 7 - 10
```

## 5. Hygiene, Checksums & Verification Gates
- **Core hygiene grep (`PLAN_1B.md` §6.2 pattern):** `0` matches across `src/LD10/*.lean` (`\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`).
- **Extended hygiene grep (`PLAN_1B.md` §6.2 pattern):** `0` matches across `src/LD10/*.lean` (`set_option|local instance|attribute\s*\[.*instance|interval_cases|\baxiom\b|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|macro|elab|syntax`).
- **`.olean` placement check (`find /workspace/research/STRC6/ld10 -name '*.olean'`):** `0` `.olean` files inside `/workspace/research/STRC6/ld10/` (all `.olean` artifacts reside strictly under `/tmp/ld10/LD10/`).
- **Immutable spec hashes (`sha256sum -c PROOF_1B_D10.md.sha256 PLAN_1B.md.sha256 CRITIQUE_1B.md.sha256`):**
  - `PROOF_1B_D10.md: OK`
  - `PLAN_1B.md: OK`
  - `CRITIQUE_1B.md: OK`
- **Source manifest ([`HASHES.sha256`](HASHES.sha256)) verification (`sha256sum -c HASHES.sha256`):** `6 / 6 OK`.

## 6. Deviations from `PLAN_1B.md` (Incorporating `CRITIQUE_1B.md` §5 Fixes — except MINOR-1, not implemented in the packaged script)
- **`MAJOR-1` (`LD10/Sanity.lean` S4 diamond fix):** Removed `instance instDecidableRelK3WitnessAdj : DecidableRel k3Witness.Adj` entirely so `k3Witness.degree v ≤ 7` uses `k3Witness.degree_lt_card_verts` with the exact `Classical` instance expected by `LD10.case_U_eq_4_k3_killer`, and proved `hC₀ : C₀ = {4, 5, 6}` via `by ext x; simp [C₀]` rather than `rfl`.
- **`MAJOR-2` (Upfront 6-module split of `LD3/CaseU5_Algebra.lean`):** Promoted `PLAN_1B.md` Risk R1's split upfront into two modules under `namespace LD10`:
  - `LD10/CaseU5_SumBound.lean` (193 LOC, 169 MB peak): forked from `LD3/CaseU5_Algebra.lean:1–185`; exposes `exists_two_min_image`, public `nonEdgeCount`, `nonEdgeCount_comm`/`nonEdgeCount_union_left`/`nonEdgeCount_union_right`/`nonEdgeCount_self_le` (made non-private so `CaseU5_Algebra_D10` reuses `nonEdgeCount_comm` and `nonEdgeCount_self_le` directly), and Lemma B9 (`u5_compl_nbr_sum_bound_strong`).
  - `LD10/CaseU5_Algebra_D10.lean` (447 LOC, 246 MB peak): forked from `LD3/CaseU5_Algebra.lean:187–579`, importing `LD10.CaseU5_SumBound`; tightens `u5_subcase_B_card_one_d10` and `u5_subcase_B_card_ge_two_d10` to `≤ d_c + 7` (adding the `f a = 0` branch in `hN2`) and proves `case_U_eq_5_d10` for `10 ≤ Δ`.
- **`MINOR-1` (`replay.sh` pre-flight and post-build guards):** NOT implemented in the packaged `replay.sh`. The committed script rebuilds all 23 modules unconditionally and diffs the axiom output; it performs no `.olean` availability test, no `sha256sum -c HASHES.sha256` check, and no upstream replay invocation. The earlier build report records the guards described here as running in the historical `/workspace/research/STRC6/` execution only.
- **`MINOR-2` (Zero banned regex tokens in comments/docstrings):** Avoided all Gate-3 core and extended regex tokens even inside comments and docstrings across `src/LD10/*.lean` (`0` hits on both greps).
- **`MINOR-4` (`LD10/Sanity.lean` S4 statement strengthened):** Strengthened `k3_killer_nonvacuity_d7` from `({s(4, 5), s(5, 6), s(6, 4)}).card ≤ 5 * 7 - 10` to `let S := {s((4 : Fin 7), (5 : Fin 7)), s((5 : Fin 7), (6 : Fin 7)), s((6 : Fin 7), (4 : Fin 7))}; IsC6Free k3Witness ∧ IsStrongCliqueSet k3Witness S ∧ S.card ≤ 5 * 7 - 10`, invoking `LD10.case_U_eq_4_k3_killer` explicitly at `Δ = 7`.
- **Internal helper refactoring & LOC notes:**
  - `LD10/CaseU4_K3.lean` is 999 LOC (vs `PLAN_1B.md`'s 410–470 LOC estimate) due to explicit 15-inequality pairwise distinctness checks in `false_of_six_cycle` and explicit 5-way edge-cover bounds, while remaining well within memory/time budgets (`232 MB` peak, `6s`). Private helpers extracted: `union_ge_two_or_common_singleton`, `false_of_six_cycle`, `strongAdj_disjoint_pair`, `ne_of_mem_disj`, `mem_I₀_parts`, `card_edge_filter_incident_le`, `card_edge_filter_between_le`.
  - `LD10/CaseU4_D10.lean` extracts private `close_u4_K33` to share the `K33_contains_C6` closure between Subcases 4.1A and 4.1B.

Status: READY FOR VERIFY
