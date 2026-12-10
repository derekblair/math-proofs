# Independent Verification Report: `LD10` Formalization of Theorem 1B ($k = 3$, $\Delta \ge 10$)

- **Date:** 2026-11-29 (PST)
- **Role:** Fresh independent verifier (`LD10VERIFY`; strictly read-only outside `STRC6/ld10/VERIFY_1B.md` + `.sha256` and `/tmp/ld10v/`).
- **Inputs Audited:** [PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md), [PLAN_1B.md](file:///workspace/research/STRC6/ld10/PLAN_1B.md), [CRITIQUE_1B.md](file:///workspace/research/STRC6/ld10/CRITIQUE_1B.md), [BUILD_REPORT.md](file:///workspace/research/STRC6/ld10/BUILD_REPORT.md), [BUILD_PROGRESS.md](file:///workspace/research/STRC6/ld10/BUILD_PROGRESS.md), [HASHES.sha256](file:///workspace/research/STRC6/ld10/HASHES.sha256), [replay.sh](file:///workspace/research/STRC6/ld10/replay.sh), `STRC6/ld10/src/LD10/*.lean`, plus read-only upstream `STRC6/ld3/src/LD3/*.lean` (PR #204) and `STRC6/cckp43/src/CCKP43/*.lean` (PR #188).
- **Toolchain:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (`-j1 -M 3000 -s 65536 -R /tmp/ld10v`).
- **Isolation:** `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld10v"` — zero reuse of `/tmp/cckp43`, `/tmp/ld3`, or `/tmp/ld10` `.olean` artifacts. `/tmp/mlp.txt` inspected directly and confirmed to contain only pinned `formal-conjectures` packages (`Cli`, `batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `mathlib`, `formal-conjectures`) and the Lean `v4.33.1` stdlib.

---

## 1. Checksum & Artifact Integrity Verification

All checksum manifests were independently verified via `sha256sum -c`:

1. **`STRC6/ld10/HASHES.sha256` (`6 / 6 OK`):**
   - `src/LD10/CaseU4_D10.lean`: `OK` (`9cf5aad6cc4518143b0514526c0f930269f994baf78f910413005fffa7dad0cf`)
   - `src/LD10/CaseU4_K3.lean`: `OK` (`73b809738d003b179029dde8a1bc0f2a23fa4d634f95b92e5dde362cb4ec22ab`)
   - `src/LD10/CaseU5_Algebra_D10.lean`: `OK` (`a9cbe67eba2a807a1d7af08a66588e65001f33f73ebb9540f67b860f6fe00759`)
   - `src/LD10/CaseU5_SumBound.lean`: `OK` (`7e45b01a17f9ac63bddadf9e32341e8d7477cd0429aa4999ebc0173056df6abe`)
   - `src/LD10/Main.lean`: `OK` (`f7ff2f8a23e9baba8309692114063aa8d995980f8487249eca315ddc481d5048`)
   - `src/LD10/Sanity.lean`: `OK` (`c4ace3ff154053aab779a19ecc19b838938232ec8df4230cb19055f38a3a4c62`)
2. **Immutable Spec Checksums (`3 / 3 OK`):**
   - `PROOF_1B_D10.md` (`PROOF_1B_D10.md.sha256`): `OK` (`55257f324857633635227fca941b536e4046c69d3ace5dca1551a22eee8e9836`)
   - `PLAN_1B.md` (`PLAN_1B.md.sha256`): `OK` (`8a69b5e85d78016a8862b7d4c319ae7413335356b303f0397b97afd33758448b`)
   - `CRITIQUE_1B.md` (`CRITIQUE_1B.md.sha256`): `OK` (`a72c9ee289f2fed126101848cec72bb596aa72a9b76baff447a5094c1a84e2dd`)
3. **Upstream Dependency `STRC6/ld3/HASHES.sha256` (`10 / 10 OK`):**
   - `src/LD3/CaseU4.lean`: `OK` (`9731817f42ac9b27a7977021c1f2fb13875e9d5b08dc52bdfe8fdc7425eaa19a`)
   - `src/LD3/CaseU5_Accounting.lean`: `OK` (`3d5e99af9166fc25e7582cf82d46614ad4fe2c26d833bf7718a9f373116d5ebd`)
   - `src/LD3/CaseU5_Algebra.lean`: `OK` (`23b591a866afd28f217214b1558ce26a5fcceb8e096f1060849282106df152fa`)
   - `src/LD3/CommonC6.lean`: `OK` (`c1f298c1f973357a5b189bc1f44bdcb4de196a73318b6e55030731ce0f137a85`)
   - `src/LD3/Defs.lean`: `OK` (`99c39cec3f4980e93eca2eb9636024ab1a7d707e94ebb95cd375d1d23f9037b1`)
   - `src/LD3/KST.lean`: `OK` (`e8b138abda79feabdc563476e528036c3de59f3446f5277dac59ae6b9e7724fb`)
   - `src/LD3/Main.lean`: `OK` (`287ca19d7b926e2e6b6491fa7c7f30ef57f76f8c18762340296318d9e3a5e6c6`)
   - `src/LD3/Sanity.lean`: `OK` (`982be23be4dc9658f8fed62e74297fa993a84b74b38494879a8a021a57fe50b6`)
   - `src/LD3/TutteBerge.lean`: `OK` (`b34494ddc5b250b0ba039740ed30b90453ca0d8db696aeb0a5512167c7c38180`)
   - `src/LD3/TutteBergeEasy.lean`: `OK` (`41d91cd3e6c9f17c9ca21a7066cc6d497e0d28a4018cf4559bc53ef97ef411a1`)
4. **Upstream Dependency `STRC6/cckp43/HASHES.sha256` (`8 / 8 OK`):**
   - `src/CCKP43/Defs.lean`: `OK` (`89be60916a0a4142e19f9d141c19a6d434d97cb2020d89881a3bb980eed2631c`)
   - `src/CCKP43/Special.lean`: `OK` (`458aec9d157c49de11fc1800a2a8513da7cc37a405d2b7ebfc8e1ea33f63eda8`)
   - `src/CCKP43/PathLemma.lean`: `OK` (`b2f45aa84277ca812af481d7a1f4c705b032039dc8c4b65c9285cbaec0d31306`)
   - `src/CCKP43/BipartitePath.lean`: `OK` (`bbc14f3c876732c11bbec8cd6fcb393c718907098e0980720cb2f748fb597ae9`)
   - `src/CCKP43/Claims44_45.lean`: `OK` (`8e82f386f13257ea8fd662db04f50750ab9843c0afd3d77d314d9df708c625e4`)
   - `src/CCKP43/Claim46_Main.lean`: `OK` (`7f8108c55bb7ef48d360130a47fded7ce31f0960d09fbba3a75b7446522ed96c`)
   - `src/CCKP43/Sanity.lean`: `OK` (`5a503eefac627a2c0ab26056f02d5705e43fb41b6cbc2088d535ca486e173b63`)
   - `BUILD_REPORT.md`: `OK` (`e88345048fb84b1ddccdb1591ec3e9f172cb9e0289f36df29b761c680e192f1f`)
5. **Source Completeness & Clean Workspace:**
   - Exactly `6` `.lean` files exist under `STRC6/ld10/` (`6 / 6` covered by `ld10/HASHES.sha256`).
   - Exactly `10` `.lean` files exist under `STRC6/ld3/` (`10 / 10` covered by `ld3/HASHES.sha256`).
   - Exactly `7` `.lean` files exist under `STRC6/cckp43/` (`7 / 7` covered by `cckp43/HASHES.sha256`).
   - `find /workspace/research/STRC6/ld10 -name '*.olean'` returned `0` files.

---

## 2. Clean From-Scratch Rebuild in `/tmp/ld10v/`

Only the `.lean` source files of `CCKP43` (7 files), `LD3` (10 files), and `LD10` (6 files) were copied into `/tmp/ld10v/{CCKP43,LD3,LD10}/` (`0` pre-existing `.olean` files). Every module was compiled sequentially one at a time in topological DAG order via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` invoking `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /tmp/ld10v` directly with `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld10v"`. Zero `/tmp/cckp43`, `/tmp/ld3`, or `/tmp/ld10` artifacts were referenced. Zero `rc=75` or `rc=137` retries occurred.

### 2.1 Upstream `CCKP43` Clean Rebuild (`7 / 7` Modules)

| Order | Module | Exit Code | Errors / Warnings | Wall Time | `.olean` Size (bytes) |
|---:|---|---:|---:|---:|---:|
| 1 | `CCKP43.Defs` | 0 | 0 / 0 | 3s | 1,069,360 |
| 2 | `CCKP43.Special` | 0 | 0 / 0 | 4s | 1,237,600 |
| 3 | `CCKP43.PathLemma` | 0 | 0 / 0 | 5s | 2,290,264 |
| 4 | `CCKP43.BipartitePath` | 0 | 0 / 0 | 3s | 650,520 |
| 5 | `CCKP43.Claims44_45` | 0 | 0 / 0 | 7s | 2,371,480 |
| 6 | `CCKP43.Claim46_Main` | 0 | 0 / 0 | 6s | 1,902,912 |
| 7 | `CCKP43.Sanity` | 0 | 0 / 0 | 8s | 1,414,832 |

### 2.2 Upstream `LD3` Clean Rebuild (`10 / 10` Modules)

| Order | Module | Exit Code | Errors / Warnings | Wall Time | `.olean` Size (bytes) |
|---:|---|---:|---:|---:|---:|
| 1 | `LD3.Defs` | 0 | 0 / 0 | 2s | 222,368 |
| 2 | `LD3.TutteBergeEasy` | 0 | 0 / 0 | 3s | 760,944 |
| 3 | `LD3.TutteBerge` | 0 | 0 / 0 | 3s | 1,035,376 |
| 4 | `LD3.CommonC6` | 0 | 0 / 0 | 3s | 961,224 |
| 5 | `LD3.KST` | 0 | 0 / 0 | 3s | 1,489,080 |
| 6 | `LD3.CaseU4` | 0 | 0 / 0 | 8s | 2,440,248 |
| 7 | `LD3.CaseU5_Accounting` | 0 | 0 / 0 | 8s | 1,817,552 |
| 8 | `LD3.CaseU5_Algebra` | 0 | 0 / 0 | 7s | 2,840,024 |
| 9 | `LD3.Main` | 0 | 0 / 0 | 2s | 190,440 |
| 10 | `LD3.Sanity` | 0 | 0 / 0 | 3s | 1,123,112 |

### 2.3 Target `LD10` Clean Rebuild (`6 / 6` Modules) & `.olean` Hash Comparison

| Order | Module | Exit Code | Errors / Warnings | Wall Time | `.olean` Size (bytes) | `.olean` SHA-256 Matches `BUILD_REPORT.md` |
|---:|---|---:|---:|---:|---:|:---:|
| 1 | `LD10.CaseU4_K3` | 0 | 0 / 0 | 6s | 2,398,464 | Exact match (`2a7f7eda...`) |
| 2 | `LD10.CaseU4_D10` | 0 | 0 / 0 | 3s | 1,328,368 | Exact match (`d260631b...`) |
| 3 | `LD10.CaseU5_SumBound` | 0 | 0 / 0 | 2s | 753,840 | Exact match (`d4b0e025...`) |
| 4 | `LD10.CaseU5_Algebra_D10` | 0 | 0 / 0 | 7s | 2,508,952 | Exact match (`3bbec85a...`) |
| 5 | `LD10.Main` | 0 | 0 / 0 | 2s | 180,368 | Exact match (`62c55650...`) |
| 6 | `LD10.Sanity` | 0 | 0 / 0 | 4s | 1,252,696 | Exact match (`4e832e55...`) |

Full SHA-256 comparison (`/tmp/ld10v/LD10/*.olean` vs. `BUILD_REPORT.md` §2):
```text
d260631b7f8ace5fd21cc1e11ff7b037d784138712db2fc5e19fd7aff7c52389  CaseU4_D10.olean  (EXACT MATCH)
2a7f7eda942d26de16d0375d699470e77ad1311bf9d469f3fdd5b0cae0edde89  CaseU4_K3.olean  (EXACT MATCH)
3bbec85ac6f86977405701f7c35e7f94499c7e87b80aff57e0ea55417615a112  CaseU5_Algebra_D10.olean  (EXACT MATCH)
d4b0e0252f4f777af00a260146e9c65401dc729aaa82e7da101f87b8a231a36a  CaseU5_SumBound.olean  (EXACT MATCH)
62c55650a089de1a2d0fdab91c0f60da45451710796e8927afe1d760a2a45b04  Main.olean  (EXACT MATCH)
4e832e5560464194cf081d91d7fae223552a439284a43277133d19c3d20dcc36  Sanity.olean  (EXACT MATCH)
```
All 6 `LD10` `.olean` outputs are byte-for-byte identical to the checksums reported in `BUILD_REPORT.md`.

---

## 3. Axiom Audit & Static Hygiene Audit

### 3.1 Independent `#print axioms` Audit (`/tmp/ld10v/AuditTypes.lean`)

Using an independent verifier module `/tmp/ld10v/AuditTypes.lean` compiled cleanly against the isolated `/tmp/ld10v/` `.olean`s via `run_low_lean_candidate_v3.sh 600` (`rc=0`, `0` errors, `0` warnings), `#print axioms` was executed on all 21 `BUILD_REPORT.md` §3 declarations plus all 10 remaining public definitions/lemmas in `LD10` (31 declarations total). Every declaration depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms):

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
'LD10.nonEdgeCount_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.nonEdgeCount_union_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.nonEdgeCount_union_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.nonEdgeCount_self_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u5_compl_nbr_sum_bound_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u5_subcase_B_card_one_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.u5_subcase_B_card_ge_two_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.case_U_eq_5_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.c6free_strongClique_le_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.c6free_strongClique_le_maxDegree_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.c6free_strongClique_le_fin_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.hairyK5DeltaAdj' does not depend on any axioms
'LD10.hairyK5Delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.instDecidableRelHairyK5DeltaAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.hairyK5DeltaEdges' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.hairyK5Delta_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.hairyK5Delta10_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.empty_graph_nonvacuity_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD10.k3WitnessAdj' does not depend on any axioms
'LD10.k3Witness' does not depend on any axioms
'LD10.k3_killer_nonvacuity_d7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 Static Hygiene & Artifact Placement Audit

Ran independent `grep -rnE` checks across all 6 source files in `/workspace/research/STRC6/ld10/src/LD10/`:

1. **Brief required hygiene pattern** (`\b(sorry|admit|native_decide|axiom|implemented_by|extern|opaque|unsafe|partial|set_option|interval_cases)\b|local instance|attribute\s*\[.*instance|import Mathlib$|import Mathlib\.Tactic`): **`0` matches**.
2. **Extended hygiene pattern** (`\b(csimp|debug|sorryAx|macro|elab|syntax|open_locale)\b|#eval|Lean\.ofReduceBool|Lean\.trustCompiler|@[[:space:]]*implemented_by|@[[:space:]]*extern|@[[:space:]]*csimp|@[[:space:]]*instance`): **`0` matches**.
3. **Instance inventory (`\binstance\b`):** Only `LD10/Sanity.lean:44` (`instance instDecidableRelHairyK5DeltaAdj (Δ : ℕ) : DecidableRel (hairyK5Delta Δ).Adj`), computable Boolean decidability matching `LD3/Sanity.lean`; `instDecidableRelK3WitnessAdj` was properly removed per `CRITIQUE_1B.md` `MAJOR-1`.
4. **Targeted imports:** All `import` statements across `src/LD10/*.lean` are strictly scoped to `LD3.*`, `LD10.*`, `Mathlib.Data.Finset.Max`, and `Mathlib.Combinatorics.SimpleGraph.Finite` (zero `import Mathlib` or `import Mathlib.Tactic.*`, and `LD3.CaseU5_Algebra`, `LD3.Main`, `LD3.Sanity` are not imported).
5. **`.olean` placement:** `find /workspace/research/STRC6/ld10 -name '*.olean' | wc -l` returned **`0`**.

---

## 4. Statement Fidelity, Fork Audit & Independent `AuditTypes.lean` Verification

### 4.1 Exact Elaborated Statements (Verbatim from `/tmp/ld10v/AuditTypes.lean`)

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
```

Additional sanity declarations checked verbatim:
```lean
LD10.hairyK5Delta10_concrete : (LD10.hairyK5Delta 10).maxDegree = 10 ∧
  (LD10.hairyK5DeltaEdges 10).card = 40 ∧ (LD10.hairyK5DeltaEdges 10).card ≤ 5 * (LD10.hairyK5Delta 10).maxDegree - 10

LD10.empty_graph_nonvacuity_d10 : ⊥.maxDegree ≤ 10 ∧ ∅.card ≤ 5 * 10 - 10

LD10.k3_killer_nonvacuity_d7 : have S := {s(4, 5), s(5, 6), s(6, 4)};
LD3.IsC6Free LD10.k3Witness ∧ CCKP43.IsStrongCliqueSet LD10.k3Witness S ∧ S.card ≤ 5 * 7 - 10
```

### 4.2 Side-by-Side Comparison Against Target Theorem 1B

| Mathematical Requirement (Theorem 1B) | Elaborated `LD10` Formalization | Assessment |
|---|---|---|
| Finite simple graph $G = (V, E)$ on arbitrary finite vertex set | `{V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj]` (`Fin N` in `_fin_d10`) | **Exact match.** Universe-polymorphic, includes empty graph (`Fin 0` tested by `empty_graph_nonvacuity_d10`), no connectivity/non-emptiness assumed. |
| Maximum degree $\Delta(G) \le \Delta$, $\Delta \ge 10$ | `10 ≤ Δ → G.maxDegree ≤ Δ` (`10 ≤ G.maxDegree` in `_maxDegree_d10`) | **Exact match.** `pp.explicit true` confirms `@SimpleGraph.maxDegree V G inst inst_1` uses strictly the caller's `Fintype` and `DecidableRel` instances (zero `Classical` leakage). |
| $C_6$-free (subgraph sense, chords allowed) | `¬∃ u p, p.IsCycle ∧ p.length = 6` (`@SimpleGraph.Walk.IsCycle` & `@SimpleGraph.Walk.length`) | **Exact match.** Standard Mathlib simple-cycle predicate; zero custom `IsC6Free` wrapper in headline types. |
| Strong clique: edges pairwise at line-graph distance $\le 2$ | `∀ (C : Finset (Sym2 V)), (∀ e ∈ C, e ∈ G.edgeSet) → (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ he₁ he₂, G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)` | **Exact match.** Pure Mathlib `SimpleGraph.lineGraph` + `SimpleGraph.edist` over `ENat` (so unreachable pairs have `edist = ⊤ ≰ 2`). Zero custom `IsStrongCliqueSet` wrapper in headline types. |
| Upper bound $|C| \le 5(\Delta - 2)$ with no $\mathbb{N}$-subtraction traps | `C.card ≤ 5 * Δ - 10` (with `10 ≤ Δ`) | **Exact match.** Since `10 ≤ Δ`, `5 * Δ ≥ 50 ≥ 10` and `Δ ≥ 2`, so `5 * Δ - 10 = 5 * (Δ - 2)` in `ℕ` with zero underflow/truncation; verified directly in `/tmp/ld10v/AuditTypes.lean` for all three headline theorems. |
| Sharpness for every $\Delta \ge 10$, including $\Delta = 10$ | `hairyK5Delta_sharp` (`∀ Δ, 10 ≤ Δ → ... ∧ card = 5 * Δ - 10 ∧ card ≤ 5 * maxDegree - 10`) + `hairyK5Delta10_concrete` (`Δ = 10`, `Fin 35`, `maxDegree = 10`, `card = 40`) | **Exact match.** `5 * (Δ - 3) ≥ 35` for all `Δ ≥ 10` (no `Nat` underflow); `pp.explicit true` confirms `hairyK5Delta_sharp` uses computable `instDecidableRelHairyK5DeltaAdj Δ`. |
| Non-vacuity & genuine theorem invocation | `/tmp/ld10v/AuditTypes.lean` `MetaM` constant-usage check + computable `star10 : SimpleGraph (Fin 11)` test outside `Classical` | **Verified:** `k3_killer_nonvacuity_d7` invokes `LD10.case_U_eq_4_k3_killer`; `hairyK5Delta_sharp` & `empty_graph_nonvacuity_d10` invoke `LD10.c6free_strongClique_le_fin_d10`; `hairyK5Delta10_concrete` invokes `LD10.c6free_strongClique_le_maxDegree_d10`; `c6free_strongClique_le_d10` applies seamlessly to a fresh computable `DecidableRel` graph without `open scoped Classical`. |

### 4.3 Fork & Deviation Audit (`BUILD_PROGRESS.md` / `CRITIQUE_1B.md` Fixes vs. `LD3` Origins)

Every `LD10` fork was diffed line-by-line (`diff -u`) against its verified `LD3` origin and audited for hidden weakenings:

1. **`LD10/CaseU5_SumBound.lean` vs. `LD3/CaseU5_Algebra.lean:1–185` (`MAJOR-2` split part 1):**
   - Changes: `namespace LD10`, imports `LD3.CaseU5_Accounting` + `Mathlib.Data.Finset.Max`, makes `nonEdgeCount` and its 4 algebraic lemmas (`_comm`, `_union_left`, `_union_right`, `_self_le`) public, and **strengthens** `u5_compl_nbr_sum_bound` to division-free `u5_compl_nbr_sum_bound_strong` retaining `+ nonEdgeCount G N N`. Identical hypotheses, strictly stronger conclusion. **No weakening.**
2. **`LD10/CaseU5_Algebra_D10.lean` vs. `LD3/CaseU5_Algebra.lean:186–579` (`MAJOR-2` split part 2):**
   - Changes: `namespace LD10`, imports `LD10.CaseU5_SumBound`, **tightens** `u5_subcase_B_card_one_d10` and `u5_subcase_B_card_ge_two_d10` from `≤ d_c + 8` to `≤ d_c + 7` (adding the `f a = 0` branch proving `a ∈ B`, `ex c = 0`, `¬ G.Adj a b`, `2 ≤ nonEdgeCount G N N`), and **strengthens** `case_U_eq_5_d10` from `11 ≤ Δ` to `10 ≤ Δ`. **No weakening.**
3. **`LD10/CaseU4_D10.lean` vs. `LD3/CaseU4.lean:320–576`:**
   - Changes: `namespace LD10`, strengthens `hΔ` from `11 ≤ Δ` to `10 ≤ Δ`, replaces `LD3.exists_unique_comp_of_compHalfSum_one` with `LD10.exists_unique_comp_k3_or_le_two`, dispatches the `H[C₀] ≅ K₃` branch to `LD10.case_U_eq_4_k3_killer` (`7 ≤ Δ`), and replays Subcases 4.1A/4.1B verbatim under `eC₀ ≤ 2` (factoring the repeated `K33_contains_C6` call into private `close_u4_K33`). **No weakening.**
4. **`LD10/Main.lean` vs. `LD3/Main.lean`:**
   - Changes: `namespace LD10`, strengthens `11 ≤ Δ` / `11 ≤ G.maxDegree` to `10 ≤ Δ` / `10 ≤ G.maxDegree`, dispatches `U.card ≤ 3` to unchanged `LD3.case_U_le_3 hΔ` (already verified for `10 ≤ Δ` in `LD3/KST.lean:242`), `U.card = 4` to `LD10.case_U_eq_4_d10`, and `U.card = 5` to `LD10.case_U_eq_5_d10`. Preserves the exact `Nat.card` `DecidableRel` isolation bridge. **No weakening.**
5. **`LD10/Sanity.lean` vs. `LD3/Sanity.lean:1–290` (`MAJOR-1` & `MINOR-4` fixes):**
   - Changes: lowers `hairyK5Delta_sharp` to `10 ≤ Δ`, updates concrete boundary witness to `Δ = 10` (`Fin 35`, `|C| = 40`), updates `empty_graph_nonvacuity_d10` to `Δ = 10`, removes `instDecidableRelK3WitnessAdj` (`MAJOR-1`), proves `hC₀` via `ext x; simp [C₀]`, and strengthens `k3_killer_nonvacuity_d7` (`MINOR-4`) to assert `IsC6Free k3Witness ∧ IsStrongCliqueSet k3Witness S ∧ S.card ≤ 5 * 7 - 10` invoking `LD10.case_U_eq_4_k3_killer`. **No weakening.**
6. **`LD10/CaseU4_K3.lean` (new, 999 LOC vs. `PLAN_1B.md` estimate 410–470 LOC):**
   - Purely new module implementing Lemma B1 (`exists_unique_comp_k3_or_le_two`), Claims A–D (Lemmas B2–B6), and Theorem B7 (`case_U_eq_4_k3_killer`, `7 ≤ Δ`). All 999 lines inspected directly: extra LOC reflects explicit 15-inequality distinctness arguments in `false_of_six_cycle` and clean private helper lemmas, with zero extra hypotheses and exact match to `PROOF_1B_D10.md` §3.1–§3.3. **No weakening.**
7. **`MINOR-1` & `MINOR-2` (`replay.sh` and comment hygiene):** MINOR-2 confirmed (zero banned regex tokens appear even in comments/docstrings). MINOR-1 is NOT implemented in the packaged `replay.sh`: the committed script rebuilds all 23 modules unconditionally and diffs the axiom output, with no `sha256sum -c HASHES.sha256` check and no upstream `.olean` availability test. The earlier build report records the guards as running in the historical `/workspace/research/STRC6/` execution only.

---

## 5. Tamper Tests (`/tmp/ld10v/tamper/`)

Eight independent tamper tests were executed on copies under `/tmp/ld10v/tamper/` against the clean isolated `/tmp/ld10v/` `.olean`s via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` invoking `lean` directly. Every tamper either failed elaboration/typechecking (`rc=1`) or was flagged across all three verification gates:

| Test | Target Copy | Tamper Applied | Exit Code | Observed Result |
|---|---|---|---:|---|
| **T1** | `T1_Main_5to4.lean` | `5 * Δ - 10` $\to$ `4 * Δ - 10` (and `maxDegree`) in `LD10/Main.lean` | `1` | **FAIL (expected):** Type mismatch across all 3 dispatch branches (`case_U_le_3`, `case_U_eq_4_d10`, `case_U_eq_5_d10`: got `C.card ≤ 5 * Δ - 10`, expected `C.card ≤ 4 * Δ - 10`). |
| **T2** | `T2_Main_10to9.lean` | `10 ≤ Δ` $\to$ `9 ≤ Δ` (and `10 ≤ G.maxDegree` $\to$ `9 ≤ G.maxDegree`) in `LD10/Main.lean` | `1` | **FAIL (expected):** Application type mismatch on `hΔ` across all 3 branches (`case_U_le_3`, `case_U_eq_4_d10`, `case_U_eq_5_d10`: got `9 ≤ Δ`, expected `10 ≤ Δ`). |
| **T3** | `T3_CaseU4_D10_10to9.lean` | `(hΔ : 10 ≤ Δ)` $\to$ `(hΔ : 9 ≤ Δ)` inside `LD10/CaseU4_D10.lean` | `1` | **FAIL (expected):** `omega` failed at line 65 (Subcase 4.0: $4 \cdot 9 = 36 > 35$) and line 102 (`hbudget` under $e_{C_0} \le 2$ at $\Delta = 9$: budget $2 \not\le 1$). |
| **T4** | `T4_CaseU5_D10_10to9.lean` | `(hΔ : 10 ≤ Δ)` $\to$ `(hΔ : 9 ≤ Δ)` inside `LD10/CaseU5_Algebra_D10.lean` | `1` | **FAIL (expected):** `omega` failed at line 437 (`u5_p3weak_trigger` inequality $M_a + M_b + 3 \le \Delta + d_c$ fails when $M_a + M_b = d_c + 7$ and $\Delta = 9$). |
| **T5** | `T5_CaseU4_K3_7to6.lean` | `(hΔ : 7 ≤ Δ)` $\to$ `(hΔ : 6 ≤ Δ)` inside `LD10/CaseU4_K3.lean` | `1` | **FAIL (expected):** `omega` failed at lines 971, 981, 997 (`25 > 20`, `6 + 18 = 24 > 20`, `2*6 + 10 = 22 > 20` at $\Delta = 6$). |
| **T6** | `T6_Main_dropC6.lean` | Replace `hC6` hypothesis with `(hC6 : True)` in `LD10/Main.lean` | `1` | **FAIL (expected):** Type mismatch at `matchingNumber_le_five`, `case_U_le_3`, `case_U_eq_4_d10`, `case_U_eq_5_d10` (got `True`, expected `IsC6Free G`). |
| **T7** | `T7_CaseU4_K3_dropHdel.lean` | Replace `hdel_mem` hypothesis with `(hdel_mem : True)` in `LD10/CaseU4_K3.lean` | `1` | **FAIL (expected):** Error at line 872 (`Function expected at hdel_mem`), confirming Finding F7 / Lemma B1's explicit $E(H - U) = E(H[C_0])$ hypothesis is genuinely used. |
| **T8** | `T8_Main_sorry.lean` | Replace body of `c6free_strongClique_le_d10` with `sorry` | `0` (flagged) | **FLAGGED (expected):** Lean emitted `warning: declaration uses 'sorry'`; `#print axioms` reported `sorryAx` on all 3 headline theorems; static hygiene grep flagged `65:  sorry`. |

---

## 6. Final Verification Summary

- All source, spec, and upstream checksum manifests verified `OK` (`6/6` `ld10`, `3/3` immutable spec `.sha256`, `10/10` `ld3`, `8/8` `cckp43`).
- Clean from-scratch isolated rebuild in `/tmp/ld10v/` compiled `23 / 23` modules (`7` `CCKP43` + `10` `LD3` + `6` `LD10`) with `rc=0`, `0` errors, `0` warnings, `0` retries, and `6 / 6` byte-for-byte `.olean` SHA-256 matches with `BUILD_REPORT.md`.
- All `31 / 31` public `LD10` declarations (including all `21 / 21` `BUILD_REPORT.md` §3 declarations) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`; static hygiene greps returned `0` matches; `0` `.olean` files reside in `STRC6/ld10/`.
- Headline theorems (`c6free_strongClique_le_d10`, `c6free_strongClique_le_maxDegree_d10`, `c6free_strongClique_le_fin_d10`) are 100% pure Mathlib (`pp.explicit true` verified, zero `Classical` leakage, zero extra hypotheses, zero `Nat`-subtraction traps), non-vacuous, and sharp for every $\Delta \ge 10$ including $\Delta = 10$ (`hairyK5Delta_sharp`, `hairyK5Delta10_concrete`, `empty_graph_nonvacuity_d10`, `k3_killer_nonvacuity_d7`).
- Every fork and deviation in `BUILD_PROGRESS.md` was audited line-by-line against `LD3` origins with zero weakening.
- All `8 / 8` tamper tests failed typechecking or were flagged cleanly.

Verdict: PASS
