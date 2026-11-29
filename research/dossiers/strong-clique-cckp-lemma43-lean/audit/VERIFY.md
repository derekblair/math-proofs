# Independent Verification Report: Lean 4 Formalization of Corrected CCKP Lemma 4.3 (`STRC6/cckp43/`)

- **Verifier Role:** Fresh, independent verification session following [BRIEF_L43V.md](file:///workspace/research/STRC6/BRIEF_L43V.md).
- **Date:** 2026-11-29 (PST)
- **Toolchain:** Lean `v4.33.1` (`/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`), pinned Mathlib from `/tmp/mlp.txt`.
- **Scope:** Corrected CCKP Lemma 4.3 (`lem:matching`) for all $k \ge 3$ across the 7 modules in `/workspace/research/STRC6/cckp43/src/CCKP43/`. No claims beyond CCKP Lemma 4.3.
- **Isolation:** Zero `.olean` reuse from `/tmp/cckp43`; all builds, axiom audits, elaborated-type dumps, and tamper tests execute strictly in `/tmp/l43v/` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh`.

---

## 1. Checksum & Workspace Integrity Verification

Executed inside `/workspace/research/STRC6/cckp43`:
```bash
sha256sum -c HASHES.sha256
sha256sum -c PLAN.md.sha256
sha256sum -c CORRECTED_PROOF_v2.md.sha256
sha256sum -c CORRECTED_PROOF_v2_REVIEW.md.sha256
```

**Result:** All **11 / 11** checksums passed `OK`:

| File | SHA-256 | Checksum File | Status |
|---|---|---|---|
| `src/CCKP43/Defs.lean` | `89be60916a0a4142e19f9d141c19a6d434d97cb2020d89881a3bb980eed2631c` | `HASHES.sha256` | `OK` |
| `src/CCKP43/Special.lean` | `458aec9d157c49de11fc1800a2a8513da7cc37a405d2b7ebfc8e1ea33f63eda8` | `HASHES.sha256` | `OK` |
| `src/CCKP43/PathLemma.lean` | `b2f45aa84277ca812af481d7a1f4c705b032039dc8c4b65c9285cbaec0d31306` | `HASHES.sha256` | `OK` |
| `src/CCKP43/BipartitePath.lean` | `bbc14f3c876732c11bbec8cd6fcb393c718907098e0980720cb2f748fb597ae9` | `HASHES.sha256` | `OK` |
| `src/CCKP43/Claims44_45.lean` | `8e82f386f13257ea8fd662db04f50750ab9843c0afd3d77d314d9df708c625e4` | `HASHES.sha256` | `OK` |
| `src/CCKP43/Claim46_Main.lean` | `7f8108c55bb7ef48d360130a47fded7ce31f0960d09fbba3a75b7446522ed96c` | `HASHES.sha256` | `OK` |
| `src/CCKP43/Sanity.lean` | `5a503eefac627a2c0ab26056f02d5705e43fb41b6cbc2088d535ca486e173b63` | `HASHES.sha256` | `OK` |
| `BUILD_REPORT.md` | `e88345048fb84b1ddccdb1591ec3e9f172cb9e0289f36df29b761c680e192f1f` | `HASHES.sha256` | `OK` |
| `PLAN.md` | `8bd77e1817c57dacd56154f8fe45640966b27bf4499f307258893efa761a228c` | `PLAN.md.sha256` | `OK` |
| `CORRECTED_PROOF_v2.md` | `7c04db5cd7d0340f8a35da8d8977152b0042f742c68c98146d1a19775b9f6581` | `CORRECTED_PROOF_v2.md.sha256` | `OK` |
| `CORRECTED_PROOF_v2_REVIEW.md` | `a563977122f979454cb18fafe5ef93b456fa20698d0b8e74dbb86d84d8b0208e` | `CORRECTED_PROOF_v2_REVIEW.md.sha256` | `OK` |

- **Zero `.olean` files in `STRC6/cckp43/`:** `find /workspace/research/STRC6/cckp43 -name '*.olean'` returned `0` files.
- **Clean `LEAN_PATH` base (`/tmp/mlp.txt`):** Contains only pinned `formal-conjectures` / Mathlib / Batteries / Lean `v4.33.1` library paths; zero references to `/tmp/cckp43` or `STRC6`.

---

## 2. Zero-Reuse From-Scratch Rebuild (`/tmp/l43v/`)

Only the 7 `.lean` source files were copied from `/workspace/research/STRC6/cckp43/src/CCKP43/` into `/tmp/l43v/CCKP43/` (confirmed identical SHA-256 checksums, zero `.olean` files beforehand). Each module was compiled sequentially, one at a time, in DAG order via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600`:

```bash
export LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/l43v"
/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 \
  /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean \
  -j1 -M 3000 -s 65536 -R /tmp/l43v \
  -o /tmp/l43v/CCKP43/<Module>.olean /tmp/l43v/CCKP43/<Module>.lean
```

**`LEAN_PATH` verification:** `grep -E 'cckp43|STRC6'` returned empty (`CLEAN`); `/tmp/cckp43` was never referenced.

| # | Module | `rc` | Errors / Warnings | Active Lean Window (PST) | Total Elapsed (ms, incl. gate) | Peak `anon+shmem` | `.olean` Size (bytes) | `.olean` SHA-256 (matches `BUILD_REPORT.md`) |
|---:|---|---:|---|---|---:|---:|---:|---|
| 1 | `CCKP43.Defs` | `0` | `0 / 0` | `09:04:53 – 09:05:14` | `81,239` | `174 MB` | `1,069,360` | `aace9a70…` (exact match) |
| 2 | `CCKP43.Special` | `0` | `0 / 0` | `09:05:22 – 09:05:25` | `3,327` | `188 MB` | `1,237,600` | `a5423b0a…` (exact match) |
| 3 | `CCKP43.PathLemma` | `0` | `0 / 0` | `09:05:32 – 09:05:37` | `4,945` | `221 MB` | `2,290,264` | `10d2ccae…` (exact match) |
| 4 | `CCKP43.BipartitePath` | `0` | `0 / 0` | `09:05:50 – 09:05:52` | `2,600` | `154 MB` | `650,520` | `1321ab3f…` (exact match) |
| 5 | `CCKP43.Claims44_45` | `0` | `0 / 0` | `09:05:59 – 09:06:07` | `7,681` | `260 MB` | `2,371,480` | `73621e4c…` (exact match) |
| 6 | `CCKP43.Claim46_Main` | `0` | `0 / 0` | `09:06:15 – 09:06:22` | `6,533` | `228 MB` | `1,902,912` | `1586206f…` (exact match) |
| 7 | `CCKP43.Sanity` | `0` | `0 / 0` | `09:06:27 – 09:06:34` | `7,920` | `232 MB` | `1,414,832` | `d7697ac1…` (exact match) |

All **7 / 7** modules rebuilt cleanly from scratch (`rc = 0`, `0` errors, `0` warnings, peak `anon+shmem ≤ 260 MB`, bit-for-bit reproducible `.olean` outputs).

---

## 3. Axiom Audit & Static Hygiene Scan

### 3.1 Independent `#print axioms` Audit (`/tmp/l43v/AuditTypes.lean`)

An independent external file `/tmp/l43v/AuditTypes.lean` (importing `CCKP43.Claim46_Main` and `CCKP43.Sanity`, without opening `CCKP43`) ran `#print axioms` on **all 93 public declarations** across all 7 modules (every exported `theorem`, `lemma`, and core predicate `StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`, `IsTransversal`) via `run_low_lean_candidate_v3.sh 600` (`rc = 0`, `0` warnings, `0` errors).

- **Total public declarations audited:** `93` (`89` theorems/lemmas + `4` core predicates)
- **Distinct axioms observed across all 93 declarations:** `{propext, Classical.choice, Quot.sound}` ONLY (`0` occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom).

Verbatim `#print axioms` for the headline and key exported theorems:
```text
'CCKP43.StrongAdj' depends on axioms: [propext, Quot.sound]
'CCKP43.IsStrongCliqueSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.IsMatchingSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.strongAdj_iff_lineGraph_edist_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.isMatchingSet_of_subgraph_isMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.exists_subgraph_isMatching_of_isMatchingSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.list_to_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.glue_path_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.isCycle_exists_two_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.obs41_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.obs41_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.special_card4_has_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.special_card5_has_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.xmPath_prepend_nonM' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.xmPath_lift_from_mate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.lem_path1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.xmPath_failure_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.redei_hamiltonian_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.bipartite_matching_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim44_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim44_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim44_transversal_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim45_P3_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim45_transversal_no_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim46_edge_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim46_transversal_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.exists_large_transversal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_subgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.hairyK_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.hairyK5_matching_decide' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.positive_nonvacuity_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.k2_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.subgraph_nonvacuity_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
*(All remaining 56 auxiliary public lemmas in `Defs`, `Special`, `PathLemma`, `BipartitePath`, and `Claims44_45` likewise depend solely on subsets of `{propext, Classical.choice, Quot.sound}`, with 5 lemmas depending on zero axioms.)*

### 3.2 Static Hygiene Scan

Executed across all 7 files in `/workspace/research/STRC6/cckp43/src/CCKP43/*.lean`:
- **Brief hygiene regex** (`\b(sorry|admit|native_decide|axiom|implemented_by|extern|opaque|unsafe|partial|set_option)\b|local instance`): **`0` matches (`NO_MATCHES`)**.
- **Extended hygiene regex** (`csimp`, `debug`, `scoped instance`, `instance`, `import Mathlib.Tactic`, `import Mathlib$`, `#eval`, `macro`, `elab`, `notation`, `syntax`, `attribute`): **`0` code matches** (only the English word `"instance"` inside the docstring comment at `Sanity.lean:291`).
- **Attributes:** Only standard `@[simp]` on `listToWalk_support` and `listToWalk_length` in `Defs.lean`.
- **Imports:** Only targeted Mathlib modules (`SimpleGraph.{Basic,LineGraph,Metric,Paths,Matching}`, `Data.Sym.Sym2`, `Data.Finset.Card`, `Data.Fintype.Card`, `Data.List.Chain`) and internal `CCKP43.*` modules; zero imports from any other `STRC6` directory.

---

## 4. Statement Fidelity & Anti-Vacuity Audit

### 4.1 Exact Elaborated Statements (`pp.universes true`, `pp.fullNames true`)

Produced directly by Lean `v4.33.1` in `/tmp/l43v/AuditTypes.lean` (without opening `CCKP43`):

```lean
@CCKP43.StrongAdj.{u_1} : {V : Type u_1} → SimpleGraph.{u_1} V → Sym2.{u_1} V → Sym2.{u_1} V → Prop

@CCKP43.IsStrongCliqueSet.{u_1} : {V : Type u_1} → SimpleGraph.{u_1} V → Finset.{u_1} (Sym2.{u_1} V) → Prop

@CCKP43.IsMatchingSet.{u_1} : {V : Type u_1} → SimpleGraph.{u_1} V → Finset.{u_1} (Sym2.{u_1} V) → Prop

@CCKP43.strongAdj_iff_lineGraph_edist_le_two.{u_1} : ∀ {V : Type u_1} (G : SimpleGraph.{u_1} V)
  (e₁ e₂ : ↑(SimpleGraph.edgeSet.{u_1} G)),
  CCKP43.StrongAdj.{u_1} G ↑e₁ ↑e₂ ↔ LE.le.{0} (SimpleGraph.edist.{u_1} (SimpleGraph.lineGraph.{u_1} G) e₁ e₂) 2

@CCKP43.isMatchingSet_of_subgraph_isMatching.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V}
  {S : SimpleGraph.Subgraph.{u_1} G},
  SimpleGraph.Subgraph.IsMatching.{u_1} S →
    ∀ {M : Finset.{u_1} (Sym2.{u_1} V)},
      (∀ (e : Sym2.{u_1} V),
          Membership.mem.{u_1, u_1} M e → Membership.mem.{u_1, u_1} (SimpleGraph.Subgraph.edgeSet.{u_1} S) e) →
        CCKP43.IsMatchingSet.{u_1} G M

@CCKP43.exists_subgraph_isMatching_of_isMatchingSet.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V}
  {M : Finset.{u_1} (Sym2.{u_1} V)},
  CCKP43.IsMatchingSet.{u_1} G M →
    ∃ S, SimpleGraph.Subgraph.IsMatching.{u_1} S ∧ Eq.{u_1 + 1} (SimpleGraph.Subgraph.edgeSet.{u_1} S) ↑M

@CCKP43.cckp_lemma43.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V} {M : Finset.{u_1} (Sym2.{u_1} V)} {k : ℕ},
  LE.le.{0} 3 k →
    CCKP43.IsMatchingSet.{u_1} G M →
      CCKP43.IsStrongCliqueSet.{u_1} G M →
        Eq.{1} (Finset.card.{u_1} M) (HMul.hMul.{0, 0, 0} 2 k) →
          ∃ u p, SimpleGraph.Walk.IsCycle.{u_1} p ∧ Eq.{1} (SimpleGraph.Walk.length.{u_1} p) (HMul.hMul.{0, 0, 0} 2 k)

@CCKP43.cckp_lemma43_card_le.{u_1} : ∀ {V : Type u_1} (G : SimpleGraph.{u_1} V) {k : ℕ},
  LE.le.{0} 3 k →
    (¬∃ u p, SimpleGraph.Walk.IsCycle.{u_1} p ∧ Eq.{1} (SimpleGraph.Walk.length.{u_1} p) (HMul.hMul.{0, 0, 0} 2 k)) →
      ∀ (C M : Finset.{u_1} (Sym2.{u_1} V)),
        CCKP43.IsStrongCliqueSet.{u_1} G C →
          M ⊆ C →
            CCKP43.IsMatchingSet.{u_1} G M →
              LE.le.{0} (Finset.card.{u_1} M) (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 k) 1)

@CCKP43.cckp_lemma43_mathlib.{u_1} : ∀ {V : Type u_1} (G : SimpleGraph.{u_1} V) {k : ℕ},
  LE.le.{0} 3 k →
    (¬∃ u p, SimpleGraph.Walk.IsCycle.{u_1} p ∧ Eq.{1} (SimpleGraph.Walk.length.{u_1} p) (HMul.hMul.{0, 0, 0} 2 k)) →
      ∀ (C M : Finset.{u_1} (Sym2.{u_1} V)),
        (∀ (e : Sym2.{u_1} V),
            Membership.mem.{u_1, u_1} C e → Membership.mem.{u_1, u_1} (SimpleGraph.edgeSet.{u_1} G) e) →
          (∀ (e₁ : Sym2.{u_1} V),
              Membership.mem.{u_1, u_1} C e₁ →
                ∀ (e₂ : Sym2.{u_1} V),
                  Membership.mem.{u_1, u_1} C e₂ →
                    ∀ (he₁ : Membership.mem.{u_1, u_1} (SimpleGraph.edgeSet.{u_1} G) e₁)
                      (he₂ : Membership.mem.{u_1, u_1} (SimpleGraph.edgeSet.{u_1} G) e₂),
                      LE.le.{0}
                        (SimpleGraph.edist.{u_1} (SimpleGraph.lineGraph.{u_1} G) (Subtype.mk.{u_1 + 1} e₁ he₁)
                          (Subtype.mk.{u_1 + 1} e₂ he₂))
                        2) →
            M ⊆ C →
              (∀ (e₁ : Sym2.{u_1} V),
                  Membership.mem.{u_1, u_1} M e₁ →
                    ∀ (e₂ : Sym2.{u_1} V),
                      Membership.mem.{u_1, u_1} M e₂ →
                        ∀ (v : V),
                          Membership.mem.{u_1, u_1} e₁ v → Membership.mem.{u_1, u_1} e₂ v → Eq.{u_1 + 1} e₁ e₂) →
                LE.le.{0} (Finset.card.{u_1} M) (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 k) 1)

@CCKP43.cckp_lemma43_fin : ∀ {N k : ℕ} (G : SimpleGraph.{0} (Fin N)),
  LE.le.{0} 3 k →
    (¬∃ u p, SimpleGraph.Walk.IsCycle.{0} p ∧ Eq.{1} (SimpleGraph.Walk.length.{0} p) (HMul.hMul.{0, 0, 0} 2 k)) →
      ∀ (C M : Finset.{0} (Sym2.{0} (Fin N))),
        (∀ (e : Sym2.{0} (Fin N)), Membership.mem.{0, 0} C e → Membership.mem.{0, 0} (SimpleGraph.edgeSet.{0} G) e) →
          (∀ (e₁ : Sym2.{0} (Fin N)),
              Membership.mem.{0, 0} C e₁ →
                ∀ (e₂ : Sym2.{0} (Fin N)),
                  Membership.mem.{0, 0} C e₂ →
                    ∀ (he₁ : Membership.mem.{0, 0} (SimpleGraph.edgeSet.{0} G) e₁)
                      (he₂ : Membership.mem.{0, 0} (SimpleGraph.edgeSet.{0} G) e₂),
                      LE.le.{0}
                        (SimpleGraph.edist.{0} (SimpleGraph.lineGraph.{0} G) (Subtype.mk.{1} e₁ he₁)
                          (Subtype.mk.{1} e₂ he₂))
                        2) →
            M ⊆ C →
              (∀ (e₁ : Sym2.{0} (Fin N)),
                  Membership.mem.{0, 0} M e₁ →
                    ∀ (e₂ : Sym2.{0} (Fin N)),
                      Membership.mem.{0, 0} M e₂ →
                        ∀ (v : Fin N), Membership.mem.{0, 0} e₁ v → Membership.mem.{0, 0} e₂ v → Eq.{1} e₁ e₂) →
                LE.le.{0} (Finset.card.{0} M) (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 k) 1)

@CCKP43.cckp_lemma43_subgraph.{u_1} : ∀ {V : Type u_1} (G : SimpleGraph.{u_1} V) {k : ℕ},
  LE.le.{0} 3 k →
    (¬∃ u p, SimpleGraph.Walk.IsCycle.{u_1} p ∧ Eq.{1} (SimpleGraph.Walk.length.{u_1} p) (HMul.hMul.{0, 0, 0} 2 k)) →
      ∀ (C : Finset.{u_1} (Sym2.{u_1} V)),
        (∀ (e : Sym2.{u_1} V),
            Membership.mem.{u_1, u_1} C e → Membership.mem.{u_1, u_1} (SimpleGraph.edgeSet.{u_1} G) e) →
          (∀ (e₁ : Sym2.{u_1} V),
              Membership.mem.{u_1, u_1} C e₁ →
                ∀ (e₂ : Sym2.{u_1} V),
                  Membership.mem.{u_1, u_1} C e₂ →
                    ∀ (he₁ : Membership.mem.{u_1, u_1} (SimpleGraph.edgeSet.{u_1} G) e₁)
                      (he₂ : Membership.mem.{u_1, u_1} (SimpleGraph.edgeSet.{u_1} G) e₂),
                      LE.le.{0}
                        (SimpleGraph.edist.{u_1} (SimpleGraph.lineGraph.{u_1} G) (Subtype.mk.{u_1 + 1} e₁ he₁)
                          (Subtype.mk.{u_1 + 1} e₂ he₂))
                        2) →
            ∀ (S : SimpleGraph.Subgraph.{u_1} G),
              SimpleGraph.Subgraph.IsMatching.{u_1} S →
                SimpleGraph.Subgraph.edgeSet.{u_1} S ⊆ ↑C →
                  LE.le.{0}
                    (Finset.card.{u_1} ({e ∈ C | Membership.mem.{u_1, u_1} (SimpleGraph.Subgraph.edgeSet.{u_1} S) e}))
                    (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 k) 1)
```

### 4.2 Side-by-Side Comparison Against `CORRECTED_PROOF_v2.md` (§1.1–§1.2)

| Paper Element (`CORRECTED_PROOF_v2.md` §1.1–§1.2) | Lean Formalization (`CCKP43`) | Fidelity Check |
|---|---|---|
| Simple undirected graph $G = (V, E)$ (no loops, no parallel edges) | `{V : Type u_1} (G : SimpleGraph V)` (pinned Mathlib `SimpleGraph`, symmetric & irreflexive) | **Exact** (strictly more general than finite $V$; no unnecessary `Fintype V` or `DecidableEq V`) |
| Integer $k \ge 3$ | `{k : ℕ} (hk : 3 ≤ k)` | **Exact** (proved sharp: `k2_counterexample` refutes $k = 2$) |
| Simple cycle $C_{2k}$ of length $2k$ (subgraph isomorphic to $C_{2k}$, chords allowed) | `∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k` | **Exact** — verified directly against Mathlib `Paths.lean:84–85` (`IsCycle` = non-nil trail from `u` to `u` with `p.support.tail.Nodup`, so `p.length = 2k` distinct vertices with cyclic adjacencies, chords permitted) |
| Line graph $L(G)$ and $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$ | `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` (Mathlib `LineGraph.lean:34–40`, `ENat` `edist` rules out `⊤` and $\ge 3$) | **Exact** — inlined directly in `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`; proved bi-directionally equivalent to `StrongAdj` via `strongAdj_iff_lineGraph_edist_le_two` |
| Finite strong clique $C \subseteq E(G)$ | `(C : Finset (Sym2 V))`, `∀ e ∈ C, e ∈ G.edgeSet`, pairwise `G.lineGraph.edist ≤ 2` (or `IsStrongCliqueSet G C`) | **Exact** — no maximality hypothesis |
| Ordinary matching $M \subseteq C$ (pairwise vertex-disjoint edges of $G$) | `M ⊆ C` + `∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂` (or `IsMatchingSet G M`, or `S : G.Subgraph` with `S.IsMatching`) | **Exact** — bi-directionally equivalent to Mathlib `Subgraph.IsMatching` (`Matching.lean:67`) via `isMatchingSet_of_subgraph_isMatching` & `exists_subgraph_isMatching_of_isMatchingSet`; no maximality hypothesis |
| Positive conclusion: $\|M\| = 2k \implies G$ contains $C_{2k}$ | `cckp_lemma43`: `M.card = 2 * k → ∃ u p, p.IsCycle ∧ p.length = 2 * k` | **Exact** |
| Contrapositive conclusion: $C_{2k}$-free $\implies \|M\| \le 2k - 1$ | `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`: `M.card ≤ 2 * k - 1` | **Exact** — **zero Nat-subtraction trap** (`3 ≤ k` implies `2 * k ≥ 6`, so `2 * k - 1` never underflows in `ℕ`) |
| No extra hypotheses ($\Delta(G)$, connectivity, maximality, finiteness of $V$) | None present in any of the 5 exported Lemma 4.3 theorems | **Exact** |

### 4.3 Checks for Subtle Traps, Anti-Shadowing, Defect Repairs, and Non-Vacuity

1. **Anti-Shadowing & Exact Type Assertions (`/tmp/l43v/AuditTypes.lean`):**
   - All **21** planned theorem signatures (the 20 listed in `PLAN.md:609–613` plus `subgraph_nonvacuity_k3` per Note D7) passed `@`-annotated `example` checks with `CCKP43` unopened, proving zero shadowing of any Mathlib name and exact match to `PLAN.md §1.3` / `CORRECTED_PROOF_v2.md`.
   - Verified that `cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, and `cckp_lemma43_fin` typecheck and instantiate in a `NoClassical` section **without** `open scoped Classical`. (Only `cckp_lemma43_subgraph`, `subgraph_nonvacuity_k3`, and internal lemmas whose types contain `Finset.erase`/`Finset.filter` require `open scoped Classical`, exactly matching Note D8(b) & Review F1.)
2. **Audit of `cckp_lemma43_subgraph` hypothesis `hSC`:**
   - In `Claim46_Main.lean:714`, `hSC : S.edgeSet ⊆ (C : Set (Sym2 V))` is unused inside the proof body (`let _ := hSC`) because `C.filter (· ∈ S.edgeSet)` is already a matching inside `C` for any matching subgraph `S`. Retaining `hSC` matches `PLAN.md:180` verbatim and guarantees `(C.filter (· ∈ S.edgeSet) : Set (Sym2 V)) = S.edgeSet` (so the cardinality bound applies to all of `S.edgeSet`, not merely its intersection with `C`). Non-defect, noted for completeness.
3. **Audit of Nat-subtraction across all 7 modules:**
   - Checked every `ℕ` subtraction in exported types (`2 * k - 1` under `3 ≤ k`, `M.card - 1` under `2 ≤ M.card` or `x ∈ MVerts M`, `2 * L.length - 1` under `L ≠ []`, `4 * k - 2` and `2 * k - 1` under `3 ≤ k` in `hairyK_tight`). Zero underflow traps exist.
4. **Verification of Preprint Repairs (L1–L3, L4a–d) in Source Code:**
   - **L1:** `IsTransversal` (`Claims44_45.lean:18–21`) restricts `W` strictly to `MVerts (M.erase s(x, mate M x))`, excluding `x` and `mate M x`.
   - **L2:** Claims 4.4–4.6 are proved transversal-free (`claim44_P3`, `claim44_triangle`, `claim45_P3_primes`, `claim46_edge_primes`) and lifted universally over all valid transversals (`claim44_transversal_indep`, `claim45_transversal_no_P3`, `claim46_transversal_indep` with `3 ≤ W.card`); preprint `line 706` and `line 745` call `claim44_triangle` directly (`Claims44_45.lean:790–799`, `Claim46_Main.lean:474–483`).
   - **L3:** `claim46_subcase1` splits `k = 3` vs `4 ≤ k`; `claim46_subcase2` is uniform for all `k ≥ 3` (`|M'| = 2k - 3 ≥ 3`, handling `k = 3` via `claim46_subcase2_casei`).
   - **L4a–d:** `obs41_a`, `obs41_b`, `special_card4_has_C6`, `special_card5_has_triangle`, `xmPath_lift_from_mate`, `xmPath_failure_cases`, `claim44_part2_forces_adj`, and `exists_large_transversal` are all fully proved.
5. **Non-Vacuity & Sharpness Instantiation Checks (`Sanity.lean` + `/tmp/l43v/AuditTypes.lean`):**
   - **S1 (`hairyK5_matching_decide`):** Kernel-`decide` witness (`Fin 10`, `M5.card = 5`) directly instantiates `cckp_lemma43_fin` at `k = 3`.
   - **S2 (`hairyK_tight`):** Directly plugged into `cckp_lemma43_mathlib` inside `AuditTypes.lean` for **every** `k ≥ 3` (`Fin (4 * k - 2)`, `|M| = 2k - 1`), and proved in `AuditTypes.lean` to derive `False` from any stronger bound `M.card ≤ 2 * k - 2`.
   - **S3 (`positive_nonvacuity_k3`):** Directly instantiates `cckp_lemma43` (`Fin 12`, `M6.card = 6 = 2 * 3`), producing a concrete `SimpleGraph.Walk.IsCycle` of length `6`.
   - **S4 (`k2_counterexample`):** Explicit `Fin 8`, `M4.card = 4` `x₁`-special `C₄`-free strong-clique matching; proved in `AuditTypes.lean` to derive `False` from relaxing `3 ≤ k` to `2 ≤ k` in `cckp_lemma43_fin`.
   - **S5 (`subgraph_nonvacuity_k3`):** Explicit `S : hairyK5.Subgraph` with `S.IsMatching`, `S.edgeSet ⊆ M5`, `(M5.filter (· ∈ S.edgeSet)).card = 5`, directly instantiating `cckp_lemma43_subgraph`.

---

## 5. Adversarial Tamper Tests (`/tmp/l43v/tamper/`)

Six surgical mutations (**T1–T6**) were applied strictly to isolated copies inside `/tmp/l43v/tamper/` and compiled sequentially via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600`:

| ID | Mutation (Isolated Copy in `/tmp/l43v/tamper/`) | `rc` | Observed Outcome | Status |
|---|---|---:|---|---|
| **T1** | Tighten conclusion constant `M.card ≤ 2 * k - 1` $\to$ `M.card ≤ 2 * k - 2` in `cckp_lemma43_mathlib` | `1` | `T1.lean:685:2: error: Type mismatch ... has type M.card ≤ 2 * k - 1` (expected `2 * k - 2`); `T1.lean:699:2` downstream type mismatch in `cckp_lemma43_fin` | **PASS** (rejected) |
| **T2** | Relax hypothesis `hk : 3 ≤ k` $\to$ `hk : 2 ≤ k` in `cckp_lemma43_mathlib` | `1` | `T2.lean:685:31: error: Application type mismatch: The argument hk has type 2 ≤ k` (expected `3 ≤ k`) | **PASS** (rejected) |
| **T3** | Drop strong-clique hypothesis `hC_strong` from `cckp_lemma43_mathlib` | `1` | `T3.lean:680:7: error(lean.unknownIdentifier): Unknown identifier hC_strong` (plus downstream call error in `cckp_lemma43_fin`) | **PASS** (rejected) |
| **T4** | Drop matching vertex-disjointness hypothesis `hM_disj` from `cckp_lemma43_mathlib` | `1` | `T4.lean:684:71: error(lean.unknownIdentifier): Unknown identifier hM_disj` (plus downstream call error in `cckp_lemma43_fin`) | **PASS** (rejected) |
| **T5** | Change cycle-length constant `p.length = 2 * k` $\to$ `p.length = 2 * k + 1` in `cckp_lemma43_mathlib` | `1` | `T5.lean:685:34: error: Application type mismatch: The argument hC2k has type ¬∃ u p, p.IsCycle ∧ p.length = 2 * k + 1` | **PASS** (rejected) |
| **T6** | Replace proof body of `claim44_triangle` in isolated `t6/CCKP43/Claims44_45.lean` with `sorry`, rebuild `Claims44_45` $\to$ `Claim46_Main` under isolated `LEAN_PATH` | `0` (with warning) | `Claims44_45.lean:528:8: warning: declaration uses 'sorry'`; `#print axioms` immediately exposes `sorryAx` on `claim44_triangle`, `claim44_transversal_indep`, `claim45_aux`, `claim45_P3_primes`, `claim45_transversal_no_P3`, `claim46_edge_primes`, `claim46_transversal_indep`, and **all 5** exported Lemma 4.3 theorems (`cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`) | **PASS** (flagged) |

---

## 6. Overall Assessment & Cleanup

- All 11 input checksums (`HASHES.sha256`, `PLAN.md.sha256`, `CORRECTED_PROOF_v2.md.sha256`, `CORRECTED_PROOF_v2_REVIEW.md.sha256`) passed `OK` both before and after verification; zero `.olean` files exist inside `/workspace/research/STRC6/cckp43/`.
- All 7 Lean modules rebuilt cleanly from scratch in `/tmp/l43v/CCKP43/` with zero reuse of `/tmp/cckp43`, `rc = 0`, `0` errors, `0` warnings, peak `anon+shmem ≤ 260 MB`, and bit-for-bit reproducible `.olean` checksums.
- All 93 public declarations depend exclusively on `{propext, Classical.choice, Quot.sound}`; static hygiene grep returned `0` banned matches.
- Statement fidelity against [CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md) is exact for all $k \ge 3$ (both positive and contrapositive forms, pure Mathlib notions with proved equivalences, zero extra hypotheses, zero Nat-subtraction traps, zero shadowing, all preprint repairs L1–L3 and L4a–d present, and all S1–S5 non-vacuity and sharpness witnesses genuinely instantiating the exported theorems).
- All 6 adversarial tamper tests (**T1–T6**) failed compilation or exposed `sorryAx` as expected.
- Temporary scratch directory `/tmp/l43v/` cleaned up after verification.

Verdict: PASS
