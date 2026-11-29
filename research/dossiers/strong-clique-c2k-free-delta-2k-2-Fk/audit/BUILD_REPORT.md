# Build Report (`STRC6/ffam/` — Lean 4 Formalization of `F_k`)

> **Scope & Status:** Formalization of the graph family `F_k = F_{k, k-1, 2k-2}` on `Fin (5 * k - 7)` for every `k ≥ 3` (strengthening Part A's `G_k` gap of `+1` at `Δ = 2k - 2` to `+(k - 2)` over `(2k - 1)(Δ - k + 1)` and `+(k - 3)` over `G_k`'s `2k² - 3k + 2`). Compiled sequentially via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600`.

---

## 1. Per-Module Build Summary

- **Lean binary:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` (`-j1 -M 3000 -s 65536 -R /workspace/research/STRC6/ffam/src`)
- **LEAN_PATH:** `$(cat /tmp/mlp.txt):/tmp/ffam_lean`
- **Peak memory source:** `/workspace/research/STRC6/run_low_lean.log` (`LEAN_END ... peak_anon_shmem=...MB`)

| Module | Source Path | `.olean` Output (`/tmp/ffam_lean/`) | LOC | Source Bytes | `.olean` Bytes | `rc` | Errors / Warnings | Wall Time (s) | Peak RSS (`peak_anon_shmem`) |
|---|---|---|---:|---:|---:|---:|---|---:|---:|
| `FkDisproof` | [FkDisproof.lean](file:///workspace/research/STRC6/ffam/src/FkDisproof.lean) | `/tmp/ffam_lean/FkDisproof.olean` | 1390 | 67,326 | 5,891,544 | 0 | 0 / 0 | 16.992 | 375 MB |
| `FkBridge` | [FkBridge.lean](file:///workspace/research/STRC6/ffam/src/FkBridge.lean) | `/tmp/ffam_lean/FkBridge.olean` | 371 | 17,172 | 1,100,864 | 0 | 0 / 0 | 4.766 | 152 MB |
| **Total** | — | — | **1761** | **84,498** | **6,992,408** | **0** | **0 / 0** | **21.758** | **max 375 MB** |

### Kernel `decide` Sanity Checks Note (`k = 3, 4, 5`)
- `k = 3`: edge count (`11`), `MaxDegreeLe (Fk 3) 4`, attained degree `4` at `0`, strong clique (`11`), `C_6`-freeness (`hasCycleBool 8 6 = false`), and conjecture gap (`+1`) all verified by kernel `decide`.
- `k = 4`: edge count (`23`), `MaxDegreeLe (Fk 4) 6`, attained degree `6` at `0`, strong clique (`23`), `C_8`-freeness (`hasCycleBool 13 8 = false`), and conjecture gap (`+2`) all verified by kernel `decide`.
- `k = 5`: edge count (`39`), `MaxDegreeLe (Fk 5) 8`, attained degree `8` at `0`, strong clique (`39`), and conjecture gap (`+3`) verified by kernel `decide`. The `k = 5` `C_{10}` DFS check (`hasCycleBool 18 10 (fkAdjBool 5) = false`) was omitted from Section 2 after hitting Lean's `200000` `maxHeartbeats` deterministic timeout at `whnf` (`peak_anon_shmem=706MB`, `rc=1` at `06:03 PST`); `CycleFree (Fk 5) 10` follows immediately from the general theorem `fk_c2k_free` (`k ≥ 3`).

---

## 2. Exported Statements Summary

In [FkBridge.lean](file:///workspace/research/STRC6/ffam/src/FkBridge.lean):
```lean
theorem fk_conj7_gap_mathlib {k : ℕ} (hk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (5 * k - 7))) (_ : DecidableRel G.Adj)
      (C : Finset (Sym2 (Fin (5 * k - 7)))),
      G.maxDegree = 2 * k - 2 ∧
      (¬ ∃ (u : Fin (5 * k - 7)) (p : G.Walk u u), p.IsCycle ∧ 2 * k ≤ p.length) ∧
      (¬ ∃ (u : Fin (5 * k - 7)) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k) ∧
      (∀ e, e ∈ C ↔ e ∈ G.edgeSet) ∧
      IsStrongCliqueMathlib G C (2 * k ^ 2 - 2 * k - 1) ∧
      C.card = 2 * k ^ 2 - 2 * k - 1 ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) + (k - 2) = C.card ∧
      (2 * k ^ 2 - 3 * k + 2) + (k - 3) = C.card ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) < C.card
```

---

## 3. Verbatim `#print axioms` Output

### `FkDisproof.lean` (final compile, `2026-11-29 06:31 PST`, `rc=0`)
```text
'STRC6.fk_card_edges' depends on axioms: [propext, Quot.sound]
'STRC6.fk3_card_edges' depends on axioms: [propext, Quot.sound]
'STRC6.fk3_maxDeg' depends on axioms: [propext, Quot.sound]
'STRC6.fk3_deg_attained' does not depend on any axioms
'STRC6.fk3_strongClique' depends on axioms: [propext, Quot.sound]
'STRC6.fk3_c6_free' depends on axioms: [propext, Quot.sound]
'STRC6.fk3_refutes_conj7' depends on axioms: [propext, Quot.sound]
'STRC6.fk4_card_edges' depends on axioms: [propext, Quot.sound]
'STRC6.fk4_maxDeg' depends on axioms: [propext, Quot.sound]
'STRC6.fk4_deg_attained' does not depend on any axioms
'STRC6.fk4_strongClique' depends on axioms: [propext, Quot.sound]
'STRC6.fk4_c8_free' depends on axioms: [propext, Quot.sound]
'STRC6.fk4_refutes_conj7' depends on axioms: [propext, Quot.sound]
'STRC6.fk5_card_edges' depends on axioms: [propext, Quot.sound]
'STRC6.fk5_maxDeg' depends on axioms: [propext, Quot.sound]
'STRC6.fk5_deg_attained' does not depend on any axioms
'STRC6.fk5_strongClique' depends on axioms: [propext, Quot.sound]
'STRC6.fk5_refutes_conj7' depends on axioms: [propext, Quot.sound]
'STRC6.fk_maxDeg' depends on axioms: [propext, Quot.sound]
'STRC6.fk_deg_attained' depends on axioms: [propext, Quot.sound]
'STRC6.fk_strongClique' depends on axioms: [propext, Quot.sound]
'STRC6.fk_cge_free' depends on axioms: [propext, Quot.sound]
'STRC6.fk_c2k_free' depends on axioms: [propext, Quot.sound]
'STRC6.fk_refutes_conj7' depends on axioms: [propext, Quot.sound]
'STRC6.fk_conj7_gap_all_k_ge_3' depends on axioms: [propext, Quot.sound]
```

### `FkBridge.lean` (final compile, `2026-11-29 06:41 PST`, `rc=0`)
```text
'STRC6.finDeg_eq_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.maxDegreeLe_iff_forall_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.maxDegreeLe_iff_maxDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.fk_maxDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.fk_mem_edgeSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.strongAdj_iff_lineGraph_edist_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.isStrongClique_iff_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.hasCycle_iff_exists_walk_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.fk_no_cycle_ge_2k_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
'STRC6.fk_conj7_gap_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Hygiene, Integrity & Filesystem Checks

- **Input integrity (`sha256sum -c SHA256SUMS` in `STRC6/ffam/`):**
  - `check_F.py: OK`
  - `check_F.out: OK`
  - `CANDIDATE_F.md: OK`
- **No `.olean` files in `STRC6/ffam/`:** `find /workspace/research/STRC6/ffam -name '*.olean' | wc -l` returned `0` (all `.olean` outputs are stored in `/tmp/ffam_lean/`).
- **Hygiene scan (code outside comments/docstrings) across `/workspace/research/STRC6/ffam/src/*.lean`:**
  - Banned tokens (`sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `debug`, `axiom`, `#eval`, `local instance`): **0 matches** (`[]`).
  - Bare `import Mathlib`: **0 matches** (`[]`); targeted imports only:
    - `FkDisproof.lean`: `Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.Data.Sym.Sym2`, `Mathlib.Data.Finset.Card`
    - `FkBridge.lean`: `Mathlib.Combinatorics.SimpleGraph.Finite`, `Mathlib.Combinatorics.SimpleGraph.LineGraph`, `Mathlib.Combinatorics.SimpleGraph.Metric`, `Mathlib.Combinatorics.SimpleGraph.Paths`, `FkDisproof`
  - `set_option` check: only `set_option Elab.async false` in both files (matching `GkDisproof.lean` and `GkBridge.lean`).
- **SHA-256 manifest:** Recorded in [HASHES.sha256](file:///workspace/research/STRC6/ffam/HASHES.sha256) and verified via `sha256sum -c HASHES.sha256`.

Status: READY FOR VERIFY
