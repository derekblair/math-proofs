# Independent Verification Report: `LD3` Formalization of Theorem 1A ($k = 3$, $\Delta \ge 11$)

- **Date:** 2026-11-29 (PST)
- **Role:** Fresh independent verifier (`LDVERIFY`; read-only on all project files except `VERIFY.md` / `VERIFY.md.sha256`, clean isolated build in `/tmp/ldv/`).
- **Target Specification:** [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md), [PLAN.md](file:///workspace/research/STRC6/ld3/PLAN.md), [CRITIQUE.md](file:///workspace/research/STRC6/ld3/CRITIQUE.md), [BUILD_REPORT.md](file:///workspace/research/STRC6/ld3/BUILD_REPORT.md), [BUILD_PROGRESS.md](file:///workspace/research/STRC6/ld3/BUILD_PROGRESS.md).
- **Toolchain:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (`-j1 -M 3000 -s 65536 -R /tmp/ldv`).
- **Isolation:** `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ldv"` — zero reuse of `/tmp/cckp43` or `/tmp/ld3` `.olean` artifacts; `/tmp/mlp.txt` inspected and confirmed to contain only pinned formal-conjectures packages (Mathlib, Batteries, etc.) and the Lean 4.33.1 stdlib.

---

## 1. Checksum & Artifact Integrity Verification

All checksum manifests were verified via `sha256sum -c`:

1. **`STRC6/ld3/HASHES.sha256` (`10 / 10 OK`):**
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
2. **Immutable Spec Checksums (`3 / 3 OK`):**
   - `PROOF_1A.md` (`PROOF_1A.md.sha256`): `OK` (`30d84c3bbb5075c3251b35afabf8da5dff1c732b74394d0513db929521b04261`)
   - `PLAN.md` (`PLAN.md.sha256`): `OK` (`79c2cdaa3f8d555a0c78de53cd249908113ec85e8a91c606cec492777c5d455b`)
   - `CRITIQUE.md` (`CRITIQUE.md.sha256`): `OK` (`34cd3405cd4e6dcf492438dcdc9fd0ae24a674f23ef582bdc2b59f20cdcc3f4b`)
3. **Upstream Dependency `STRC6/cckp43/HASHES.sha256` (`8 / 8 OK`):**
   - `src/CCKP43/Defs.lean`: `OK`
   - `src/CCKP43/Special.lean`: `OK`
   - `src/CCKP43/PathLemma.lean`: `OK`
   - `src/CCKP43/BipartitePath.lean`: `OK`
   - `src/CCKP43/Claims44_45.lean`: `OK`
   - `src/CCKP43/Claim46_Main.lean`: `OK`
   - `src/CCKP43/Sanity.lean`: `OK`
   - `BUILD_REPORT.md`: `OK`
4. **Source Completeness & Clean Workspace:**
   - Exactly 10 `.lean` files exist in `STRC6/ld3/`, all 10 covered by `HASHES.sha256`.
   - Exactly 7 `.lean` files exist in `STRC6/cckp43/src/CCKP43/`, all 7 covered by `cckp43/HASHES.sha256`.
   - `find /workspace/research/STRC6/ld3 -name '*.olean'` returned `0` files.

---

## 2. Clean From-Scratch Rebuild in `/tmp/ldv/`

Only the `.lean` source files of `CCKP43` (7 files) and `LD3` (10 files) were copied into `/tmp/ldv/{CCKP43,LD3}/` (`0` pre-existing `.olean` files). Every module was compiled sequentially one at a time in topological DAG order via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` invoking `lean -j1 -M 3000 -s 65536 -R /tmp/ldv` directly with `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ldv"`. No rc=75 or rc=137 retries occurred.

### 2.1 Upstream `CCKP43` Clean Rebuild (7 / 7 Modules)

| Order | Module | Exit Code | Errors / Warnings | Wall Time | `.olean` Size (bytes) |
|---:|---|---:|---:|---:|---:|
| 1 | `CCKP43.Defs` | 0 | 0 / 0 | 4s | 1,069,360 |
| 2 | `CCKP43.Special` | 0 | 0 / 0 | 3s | 1,237,600 |
| 3 | `CCKP43.PathLemma` | 0 | 0 / 0 | 5s | 2,290,264 |
| 4 | `CCKP43.BipartitePath` | 0 | 0 / 0 | 3s | 650,520 |
| 5 | `CCKP43.Claims44_45` | 0 | 0 / 0 | 7s | 2,371,480 |
| 6 | `CCKP43.Claim46_Main` | 0 | 0 / 0 | 7s | 1,902,912 |
| 7 | `CCKP43.Sanity` | 0 | 0 / 0 | 7s | 1,414,832 |

### 2.2 Target `LD3` Clean Rebuild (10 / 10 Modules)

| Order | Module | Exit Code | Errors / Warnings | Wall Time | `.olean` Size (bytes) | `.olean` SHA-256 Matches `BUILD_REPORT.md` |
|---:|---|---:|---:|---:|---:|:---:|
| 1 | `LD3.Defs` | 0 | 0 / 0 | 1s | 222,368 | Exact match (`a9e6079b...`) |
| 2 | `LD3.TutteBergeEasy` | 0 | 0 / 0 | 3s | 760,944 | Exact match (`2bc30874...`) |
| 3 | `LD3.TutteBerge` | 0 | 0 / 0 | 4s | 1,035,376 | Exact match (`921bc6b4...`) |
| 4 | `LD3.CommonC6` | 0 | 0 / 0 | 3s | 961,224 | Exact match (`fe2be5f9...`) |
| 5 | `LD3.KST` | 0 | 0 / 0 | 3s | 1,489,080 | Exact match (`34144033...`) |
| 6 | `LD3.CaseU4` | 0 | 0 / 0 | 7s | 2,440,248 | Exact match (`51274560...`) |
| 7 | `LD3.CaseU5_Accounting` | 0 | 0 / 0 | 9s | 1,817,552 | Exact match (`193b2ca4...`) |
| 8 | `LD3.CaseU5_Algebra` | 0 | 0 / 0 | 6s | 2,840,024 | Exact match (`6a92d34b...`) |
| 9 | `LD3.Main` | 0 | 0 / 0 | 2s | 190,440 | Exact match (`86553b58...`) |
| 10 | `LD3.Sanity` | 0 | 0 / 0 | 3s | 1,123,112 | Exact match (`dc4e8b91...`) |

All 10 `LD3` `.olean` outputs are byte-for-byte identical to the checksums reported in `BUILD_REPORT.md`.

---

## 3. Axiom Audit & Static Hygiene Audit

### 3.1 Independent `#print axioms` Audit (`/tmp/ldv/AuditTypes.lean`)

Using an independent verifier module `/tmp/ldv/AuditTypes.lean` compiled against `/tmp/ldv/` (`rc=0`, 0 errors, 0 warnings), `#print axioms` was run on all `PLAN.md` §7.3 headline declarations, all `BUILD_REPORT.md` exported declarations, and key internal milestone theorems. Every single declaration depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms):

```text
'LD3.c6free_strongClique_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.c6free_strongClique_le_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.c6free_strongClique_le_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.tutte_berge_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.hairyK5Delta_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.hairyK5Delta11_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.empty_graph_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.tutteBerge_sanity_star3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.matchingNumber_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.K33_contains_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.P3_weak_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.step5_bipartite_C6_common_nbrs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.kst_choose3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.c6free_card_edges_le_hKST' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.case_U_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.k3_u4_accounting' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.case_U_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.step4_u5_accounting' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.u5_compl_nbr_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.case_U_eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentAudit.audit_theorem1A_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentAudit.audit_theorem1A_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentAudit.audit_theorem1A_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentAudit.audit_textbook_strongClique_and_no_nat_sub_trap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentAudit.audit_sharpness_all_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentAudit.audit_nonvacuity_complete_K5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(During the clean rebuild of `CCKP43`, all `#print axioms` statements in `CCKP43/{Defs,Special,PathLemma,BipartitePath,Claims44_45,Claim46_Main,Sanity}.lean` also printed strictly subsets of `[propext, Classical.choice, Quot.sound]`.)

### 3.2 Static Hygiene & Cleanliness Grep

- **`PLAN.md` §7.2 regex** (`\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`):
  - `STRC6/ld3/src/LD3/*.lean`: **`0` matches**
  - `STRC6/cckp43/src/CCKP43/*.lean`: **`0` matches**
- **Extended hygiene regex** (`set_option|local instance|attribute\s*\[.*instance|interval_cases|\baxiom\b|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|macro|elab|syntax`):
  - `STRC6/ld3/src/LD3/*.lean`: `0` code matches (1 docstring comment at `src/LD3/KST.lean:4` noting `Uses omega/rcases instead of interval_cases (MAJOR-1)`).
  - `STRC6/cckp43/src/CCKP43/*.lean`: `0` matches.
- **All `instance` declarations in `LD3`:** Only 3 benign computable `DecidableRel` instances in `src/LD3/Sanity.lean` (`instDecidableRelHairyK5DeltaAdj` line 39, `star3.Adj` line 294, `path3.Adj` line 305); zero global/local instances in `Defs`..`Main`.
- **`.olean` placement:** `0` `.olean` files in `STRC6/ld3/` and `0` in `STRC6/cckp43/`.

---

## 4. Statement Fidelity, Anti-Vacuity, and Deviation Audit

### 4.1 Exact Elaborated Statements (Captured via `/tmp/ldv/AuditTypes.lean`, NO `open scoped Classical`)

```lean
@LD3.c6free_strongClique_le : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj]
  {Δ : ℕ},
  11 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 V)),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 5 * Δ - 10

@LD3.c6free_strongClique_le_maxDegree : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj],
  11 ≤ G.maxDegree →
    (¬∃ u p, p.IsCycle ∧ p.length = 6) →
      ∀ (C : Finset (Sym2 V)),
        (∀ e ∈ C, e ∈ G.edgeSet) →
          (∀ e₁ ∈ C,
              ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
            C.card ≤ 5 * G.maxDegree - 10

@LD3.c6free_strongClique_le_fin : ∀ {N Δ : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
  11 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 (Fin N))),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 5 * Δ - 10

@LD3.tutte_berge_exists : ∀ {V : Type u_1} [inst : Fintype V] (H : SimpleGraph V),
  ∃ U,
    U.card + LD3.compHalfSum H U = LD3.matchingNumber H ∧
      2 * LD3.matchingNumber H + LD3.oddCompCard H U = Fintype.card V + U.card

LD3.hairyK5Delta_sharp : ∀ (Δ : ℕ),
  11 ≤ Δ →
    (LD3.hairyK5Delta Δ).maxDegree = Δ ∧
      (¬∃ u p, p.IsCycle ∧ p.length = 6) ∧
        (∀ e ∈ LD3.hairyK5DeltaEdges Δ, e ∈ (LD3.hairyK5Delta Δ).edgeSet) ∧
          (∀ e₁ ∈ LD3.hairyK5DeltaEdges Δ,
              ∀ e₂ ∈ LD3.hairyK5DeltaEdges Δ,
                ∀ (he₁ : e₁ ∈ (LD3.hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (LD3.hairyK5Delta Δ).edgeSet),
                  (LD3.hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
            (LD3.hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
              (LD3.hairyK5DeltaEdges Δ).card ≤ 5 * (LD3.hairyK5Delta Δ).maxDegree - 10
```

Inspection with `set_option pp.explicit true` on `@LD3.c6free_strongClique_le` confirmed that every single head symbol and implicit typeclass instance in its elaborated type is pure Lean/Mathlib (`Fintype`, `SimpleGraph`, `DecidableRel`, `SimpleGraph.maxDegree`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Walk.length`, `Finset`, `Sym2`, `SimpleGraph.edgeSet`, `SimpleGraph.lineGraph`, `SimpleGraph.edist`, `ENat`, `Nat`) — **zero** custom `LD3.*`/`CCKP43.*` definitions and **zero** leaked `Classical` instances.

### 4.2 Side-by-Side Comparison with Theorem 1A of `PROOF_1A.md`

| Mathematical Requirement (`PROOF_1A.md` §1.2–§1.3, §3.2) | Formalized Lean Statement | Audit Result |
|---|---|---|
| Finite simple undirected graph $G = (V, E)$, no extra hypotheses (no connectivity, no $V \neq \emptyset$, no maximality/inducedness) | `{V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]` | **EXACT MATCH.** No `Nonempty V`, no `Connected`, no `DecidableEq V`, no inducedness/maximality assumptions. |
| Integer $\Delta \ge 11$ with $\Delta(G) \le \Delta$ | `{Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)` (and `11 ≤ G.maxDegree` corollary) | **EXACT MATCH.** Range $\Delta \ge 11$ exact; `K_5` with $\Delta(G) = 4 \le 11$ independently instantiated in `audit_nonvacuity_complete_K5`. |
| $C_6$-free in subgraph sense (chords allowed) | `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6` | **EXACT MATCH.** `Walk.IsCycle` checks distinct vertices + cycle edges only (chords permitted). |
| Strong clique $S \subseteq E(G)$ (edges pairwise at `lineGraph` distance $\le 2$) | `(C : Finset (Sym2 V))`, `∀ e ∈ C, e ∈ G.edgeSet`, `∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ he₁ he₂, G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` | **EXACT MATCH.** Independently verified in `AuditTypes.lean` (`audit_textbook_strongClique_and_no_nat_sub_trap`) that textbook strong adjacency (`∃ a ∈ e₁, ∃ b ∈ e₂, a = b ∨ G.Adj a b`) implies `lineGraph.edist ≤ 2` and hence the bound. |
| Bound $\|S\| \le 5\Delta - 10 = 5(\Delta - 2)$ (no $\mathbb{N}$-subtraction traps) | `C.card ≤ 5 * Δ - 10` | **EXACT MATCH, NO TRAP.** Since `11 ≤ Δ`, `5 * Δ ≥ 55 ≥ 10`, so `5 * Δ - 10 = 5 * (Δ - 2)` with zero truncation; `audit_textbook_strongClique_and_no_nat_sub_trap` explicitly proves `C.card ≤ 5 * (Δ - 2) ∧ C.card + 10 ≤ 5 * Δ`. |
| Sharpness for every $\Delta \ge 11$ ($H_{3, \Delta}$) | `LD3.hairyK5Delta_sharp (Δ : ℕ) (hΔ : 11 ≤ Δ)` | **EXACT MATCH.** Instantiates all hypotheses of `c6free_strongClique_le_fin` for every `Δ ≥ 11` with exact `maxDegree = Δ`, `C₆`-free, strong clique of size `5 * Δ - 10 = 5 * (Δ - 2)` (re-verified existentially in `audit_sharpness_all_delta`). |
| Tutte–Berge formula (`PROOF_1A.md` Theorem 3.3) | `LD3.tutte_berge_exists` | **EXACT MATCH.** Checked `matchingNumber` (`Defs.lean:63`, proved exact max matching card + 1-factor bridge `Defs.lean:66-143`), `delGraph` (definitional match to Mathlib's `IsTutteViolator`), `compHalfSum`, and `oddCompCard` (`SimpleGraph.oddComponents.ncard`). Non-vacuously tested on `star3` ($q = 2$) and `path3` ($q = 1$) in `tutteBerge_sanity_star3`. |

### 4.3 Audit of `BUILD_PROGRESS.md` Deviations from `PLAN.md`

Every recorded deviation (and all unrecorded minor implementation details checked by reading all 10 modules) was audited to confirm none weakens any theorem or introduces unsoundness:

- **`MAJOR-1` (`interval_cases` removed):** Replaced with `omega`/`rcases`/small `decide` in `KST.lean` and `CaseU5_Algebra.lean`. Proof-only change; preserves zero `Mathlib.Tactic.*` imports. **Does not weaken claim.**
- **`MAJOR-2` (`delGraph_edges_zero_of_compHalfSum_zero` moved):** Placed in `TutteBergeEasy.lean` instead of `CaseU4.lean`. Clean DAG fix, identical statement. **Does not weaken claim.**
- **`MAJOR-3` (`Finset.sum_eq_one_iff` replaced):** Replaced with private 14-line `finset_sum_eq_one_exists` in `CaseU4.lean`. Proof-only helper. **Does not weaken claim.**
- **`MAJOR-4` (`DecidableRel` isolation in `Main.lean`):** Public headline theorems live outside `open scoped Classical` and bridge `maxDegree ≤ Δ` via `Nat.card (G.neighborSet v) ≤ Δ` into `private theorem c6free_strongClique_le_classical`. **Improves statement purity** (no Classical instance in public types).
- **`MAJOR-5` (Computable `DecidableRel` in `Sanity.lean`):** Added computable `hairyK5DeltaAdj`, `instDecidableRelHairyK5DeltaAdj`, computable `hairyK5DeltaEdges`, and `DecidableRel` for `star3`/`path3`. **Improves sanity witness computability.**
- **`MINOR-1`–`MINOR-6`:** `loopless.irrefl`/`adj_comm` fixes; `(delGraph H U).induce c.supp` replacing `c.toSimpleGraph`; `delGraph_empty_iso` added; unused `Tutte` import removed from `TutteBergeEasy.lean`; explicit `h4`/`h5` in `Main.lean`; strengthened `hairyK5Delta11_concrete` and `tutteBerge_sanity_star3` (covering both `star3` and `path3`). **None weaken the claim.**
- **Additional minor observations (non-weakening, informational only):**
  1. `src/LD3/CaseU4.lean:9` imports `Mathlib.Data.Finset.Max` (for `Finset.exists_max_image` in Subcase 4.1A), which was not listed in `PLAN.md:530`; it is a clean non-tactic Mathlib data import.
  2. `src/LD3/Sanity.lean:2-3` header comment mentions `plus small-Δ F_{3,2,4} counterexample (MINOR-5)`, whereas `BUILD_REPORT.md:105` accurately notes the optional `Fin 8` `G_3`/`F_{3,2,4}` check was omitted (it was explicitly optional in `CRITIQUE.md:195`). This is a harmless stale comment in `Sanity.lean`'s header with zero effect on the theorem statements or proofs.

---

## 5. Tamper Tests on `/tmp/ldv/tamper/` Copies

Six targeted tamper tests were executed on copies under `/tmp/ldv/tamper/` via the Lean-only runner (`/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` invoking `lean -j1 -M 3000 -s 65536 -R /tmp/ldv`). Every tamper failed compilation or was flagged by all three verification gates:

| Test | Tamper Applied | Runner Exit Code | Observed Result |
|---|---|---:|---|
| `T1_Bound4` | Change conclusion `5 * Δ - 10` $\to$ `4 * Δ - 10` in `Main.lean` | `1` | **FAILED (rejected):** Type mismatch (`has type C.card ≤ 5 * Δ - 10, expected C.card ≤ 4 * Δ - 10`) on `case_U_le_3`, `case_U_eq_4`, `case_U_eq_5`. |
| `T2a_MainDelta10` | Weaken threshold `11 ≤ Δ` $\to$ `10 ≤ Δ` in `Main.lean` | `1` | **FAILED (rejected):** Application type mismatch (`10 ≤ Δ` vs expected `11 ≤ Δ`) in `case_U_eq_4` and `case_U_eq_5`. |
| `T2b_CaseU4Delta10` | Weaken threshold `11 ≤ Δ` $\to$ `10 ≤ Δ` inside `CaseU4.lean` | `1` | **FAILED (rejected):** `omega` failed at `CaseU4.lean:358` (`hbudget`), exhibiting an explicit integer counterexample at `Δ = 10` with `eGU + ∑ ex ≥ 2`. |
| `T3a_DropC6` | Drop `hC6` ($C_6$-freeness) hypothesis in `Main.lean` | `1` | **FAILED (rejected):** Unknown identifier `hC6` in `matchingNumber_le_five`, `case_U_le_3`, `case_U_eq_4`, `case_U_eq_5`. |
| `T3b_DropDeg` | Drop `hdeg` (`G.maxDegree ≤ Δ`) hypothesis in `Main.lean` | `1` | **FAILED (rejected):** Unknown identifier `hdeg` in `c6free_strongClique_le` and type mismatch in corollaries. |
| `T4_Sorry` | Replace body of `c6free_strongClique_le` with `sorry` | `0` (flagged) | **FLAGGED by all 3 gates:** (1) Lean warning `declaration uses 'sorry'`; (2) `#print axioms` reports `sorryAx` on `c6free_strongClique_le`, `c6free_strongClique_le_maxDegree`, and `c6free_strongClique_le_fin`; (3) hygiene grep catches `62: sorry`. |

---

## 6. Verification Summary

- **Checksums:** `10/10` `LD3` sources, `3/3` immutable specs (`PROOF_1A.md`, `PLAN.md`, `CRITIQUE.md`), and `8/8` `CCKP43` dependency entries verified `OK`; `0` unhashed `.lean` files; `0` `.olean` files in `STRC6/ld3/`.
- **Clean Rebuild:** All `7/7` `CCKP43` modules and `10/10` `LD3` modules rebuilt from `.lean`-only sources in `/tmp/ldv/` with `0` errors and `0` warnings; all `10` `LD3` `.olean` hashes match `BUILD_REPORT.md` byte-for-byte.
- **Axioms & Hygiene:** Every headline, sanity, and internal milestone theorem uses strictly `[propext, Classical.choice, Quot.sound]`; `0` hygiene violations.
- **Statement Fidelity:** Independent `/tmp/ldv/AuditTypes.lean` confirms pure-Mathlib headline statements matching Theorem 1A of `PROOF_1A.md` (with zero custom predicates, zero leaked Classical instances, zero $\mathbb{N}$-subtraction traps, independent textbook strong-clique equivalence, universal $\Delta \ge 11$ sharpness via `hairyK5Delta_sharp`, non-vacuity, and sound `CRITIQUE.md` deviations).
- **Tamper Tests:** `6/6` tamper mutations rejected or flagged.

Verdict: PASS
