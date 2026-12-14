# LD3 Build Report

## 1. Environment & Toolchain
- **Lean binary:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`
- **Flags:** `-j1 -M 3000 -s 65536 -R /workspace/research/STRC6/ld3/src`
- **Runner:** `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`mode=relaxed`, `cap=750MB`)
- **`LEAN_PATH`:** `$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3`
- **Upstream `CCKP43` checksum check (`sha256sum -c HASHES.sha256`):** all 8 entries `OK`
- **Replay script:** [`replay.sh`](replay.sh) (executed cleanly from empty `/tmp/ld3/LD3/` on 2026-11-29 14:37:55–14:38:35 PST; total wall time `40s`)

## 2. Per-Module Build Results (Clean Sequential Replay)

| Module | Source Path | LOC | Exit Code | Errors / Warnings | Wall Time | Peak Anon+Shmem | `.olean` Size (bytes) |
| :--- | :--- | ---: | ---: | :---: | ---: | ---: | ---: |
| `LD3.Defs` | `src/LD3/Defs.lean` | 162 | 0 | 0 / 0 | 1s | 141 MB | 222,368 |
| `LD3.TutteBergeEasy` | `src/LD3/TutteBergeEasy.lean` | 301 | 0 | 0 / 0 | 3s | 154 MB | 760,944 |
| `LD3.TutteBerge` | `src/LD3/TutteBerge.lean` | 361 | 0 | 0 / 0 | 3s | 172 MB | 1,035,376 |
| `LD3.CommonC6` | `src/LD3/CommonC6.lean` | 434 | 0 | 0 / 0 | 3s | 165 MB | 961,224 |
| `LD3.KST` | `src/LD3/KST.lean` | 278 | 0 | 0 / 0 | 3s | 176 MB | 1,489,080 |
| `LD3.CaseU4` | `src/LD3/CaseU4.lean` | 576 | 0 | 0 / 0 | 7s | 223 MB | 2,440,248 |
| `LD3.CaseU5_Accounting` | `src/LD3/CaseU5_Accounting.lean` | 493 | 0 | 0 / 0 | 9s | 238 MB | 1,817,552 |
| `LD3.CaseU5_Algebra` | `src/LD3/CaseU5_Algebra.lean` | 579 | 0 | 0 / 0 | 6s | 257 MB | 2,840,024 |
| `LD3.Main` | `src/LD3/Main.lean` | 97 | 0 | 0 / 0 | 2s | 140 MB | 190,440 |
| `LD3.Sanity` | `src/LD3/Sanity.lean` | 382 | 0 | 0 / 0 | 3s | 174 MB | 1,123,112 |
| **Total / Max** | — | **3,663** | **0** | **0 / 0** | **40s** | **257 MB** | — |

### Output `.olean` SHA-256 Checksums (`/tmp/ld3/LD3/`)
```text
51274560513beef63442db46e7062d25dcf5908d4d46e1c899d627b4cdebaa51  /tmp/ld3/LD3/CaseU4.olean
193b2ca4db18da9f168afac14f75549e74a681d19f3df426c8ab83c501014b48  /tmp/ld3/LD3/CaseU5_Accounting.olean
6a92d34b680eb988d66648d6d34f58e517d74595ced4e17083e71cc82746bad9  /tmp/ld3/LD3/CaseU5_Algebra.olean
fe2be5f97a965cc8a243868000f74c8c28b392fb6a78a2d501b151ae47057da8  /tmp/ld3/LD3/CommonC6.olean
a9e6079b39b790cc98f6741db39f5c2b0cfb03ee73198960558813c9763f4df2  /tmp/ld3/LD3/Defs.olean
341440331d66caa4b7ab6ec905838aad962450164ea6e89a13175486c355aa34  /tmp/ld3/LD3/KST.olean
86553b5800e37c0a8586c7c6be562be629c0e8d363b52f7d407cf16fceeaa7f7  /tmp/ld3/LD3/Main.olean
dc4e8b9132d9b0af7f73e5ae56e98bfcaf937a23efc38abc547ed22918a09e88  /tmp/ld3/LD3/Sanity.olean
921bc6b4f3d43305860a5f41cd02ebac09a9ab75a4d5c9558cb25bfcd9e1dce5  /tmp/ld3/LD3/TutteBerge.olean
2bc308744b9daa16cf0dc7640ba84de93d463e6c3bd1f6bc919006bef2fa1740  /tmp/ld3/LD3/TutteBergeEasy.olean
```

## 3. Verbatim `#print axioms` Output
Captured directly during clean `replay.sh` execution:
```text
'LD3.matchingNumber_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.tutte_berge_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.c6free_strongClique_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.c6free_strongClique_le_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.c6free_strongClique_le_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.hairyK5Delta_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.hairyK5Delta11_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.empty_graph_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LD3.tutteBerge_sanity_star3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All declarations from `PLAN.md` §7.3 (`LD3.c6free_strongClique_le`, `LD3.c6free_strongClique_le_maxDegree`, `LD3.c6free_strongClique_le_fin`, `LD3.tutte_berge_exists`, `LD3.hairyK5Delta_sharp`) depend solely on `[propext, Classical.choice, Quot.sound]`.

## 4. Public Target Signatures (`LD3/Main.lean`)
```lean
theorem c6free_strongClique_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10

theorem c6free_strongClique_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 11 ≤ G.maxDegree)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10

theorem c6free_strongClique_le_fin {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10
```

## 5. Hygiene, Checksums & Verification Gates
- **Hygiene grep (`PLAN.md` §7.2 pattern):** `0` matches across `src/LD3/*.lean` (`\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`).
- **`interval_cases` / `set_option` / `local instance` grep:** `0` tactic/command uses (the token `interval_cases` appears only once in a docstring note in `src/LD3/KST.lean:4` documenting `MAJOR-1`).
- **`.olean` placement check (`find /workspace/research/STRC6/ld3 -name '*.olean'`):** `0` `.olean` files inside `/workspace/research/STRC6/ld3/`.
- **Immutable spec hashes (`sha256sum -c PROOF_1A.md.sha256 PLAN.md.sha256 CRITIQUE.md.sha256`):**
  - `PROOF_1A.md: OK`
  - `PLAN.md: OK`
  - `CRITIQUE.md: OK`
- **Source manifest ([`HASHES.sha256`](HASHES.sha256)) verification (`sha256sum -c HASHES.sha256`):** `10 / 10 OK`.

## 6. Deviations from `PLAN.md` (Incorporating `CRITIQUE.md` §4 Fixes)
- **`MAJOR-1`:** Replaced all `interval_cases` tactic usages in `LD3/KST.lean` and `LD3/CaseU5_Algebra.lean` with `omega` + `rcases` / pattern-match `decide`, avoiding any `Mathlib.Tactic.*` import.
- **`MAJOR-2`:** Moved `delGraph_edges_zero_of_compHalfSum_zero` from `LD3/CaseU4.lean` into `LD3/TutteBergeEasy.lean` so `LD3/CaseU4.lean` and `LD3/CaseU5_Algebra.lean` share it cleanly without circular imports or duplicated proofs.
- **`MAJOR-3`:** Replaced nonexistent `Finset.sum_eq_one_iff` in `LD3/CaseU4.lean` with a private `finset_sum_eq_one_exists` helper.
- **`MAJOR-4`:** Kept all public theorems in `LD3/Main.lean` outside `open scoped Classical`; bridged `[DecidableRel G.Adj]` `maxDegree ≤ Δ` via `∀ v, Nat.card (G.neighborSet v) ≤ Δ` into `private theorem c6free_strongClique_le_classical`.
- **`MAJOR-5`:** Implemented computable `hairyK5DeltaAdj` and `DecidableRel (hairyK5Delta Δ).Adj` (plus `hairyK5DeltaEdges` via `Finset.filter`, and `star3`/`path3` decidability instances) in `LD3/Sanity.lean`.
- **`MINOR-1`–`MINOR-6`:** Fixed `loopless.irrefl` and `adj_comm` calls; replaced `c.toSimpleGraph` with `(delGraph H U).induce c.supp` in `LD3/TutteBergeEasy.lean`; added `delGraph_empty_iso` in `LD3/TutteBerge.lean`; removed unused `Mathlib.Combinatorics.SimpleGraph.Tutte` import from `LD3/TutteBergeEasy.lean`; passed explicit `h4`/`h5` in `LD3/Main.lean`; implemented `S4` (`star3` `q = 2` and `P_3` `q = 1` via `tutteBerge_sanity_star3`) in `LD3/Sanity.lean` (optional `Fin 8` `G_3` check omitted).
- **Replay script note:** `STRC6/cckp43/replay.sh` did not exist on disk in `/workspace/research/STRC6/cckp43/`, so [`replay.sh`](replay.sh) uses standard `RUN`/`LEAN`/`SRC`/`OUT`/`CCKP`/`MLP` environment-variable overrides.

Status: READY FOR VERIFY
