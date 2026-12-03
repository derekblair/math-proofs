# Independent Verification Report — Theorem 1C (`LD8`: `k = 3`, `Δ ≥ 8`, `|C| ≤ 5(Δ - 2)`)

- **Date:** 2026-11-29 (PST)
- **Role:** Fresh, independent verifier (adversarial assumption: build is wrong until shown otherwise)
- **Target package:** `/workspace/research/STRC6/ld8` (`LD8`, 20 Lean modules) on top of read-only dependencies `CCKP43` (7 modules), `LD3` (10 modules), `LD10` (6 modules)
- **Toolchain:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (`-j1 -M 3000 -s 65536`)
- **Isolated build root:** `/tmp/ld8v` (`LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld8v"`, zero reuse of `/tmp/cckp43`, `/tmp/ld3`, `/tmp/ld10`, or `/tmp/ld8`)

---

## 1. Checksum & Artifact Inventory

All SHA-256 manifests were verified against on-disk files before any build activity:

| Scope | Command | Result |
|---|---|---|
| `CCKP43` (`STRC6/cckp43/HASHES.sha256`) | `sha256sum -c HASHES.sha256` | **PASS** (8/8 OK: 7 `.lean` + `BUILD_REPORT.md`) |
| `LD3` (`STRC6/ld3/HASHES.sha256`) | `sha256sum -c HASHES.sha256` | **PASS** (10/10 OK: 10 `.lean`) |
| `LD10` (`STRC6/ld10/HASHES.sha256`) | `sha256sum -c HASHES.sha256` | **PASS** (6/6 OK: 6 `.lean`) |
| `LD8` (`STRC6/ld8/HASHES.sha256`) | `sha256sum -c HASHES.sha256` | **PASS** (20/20 OK: 20 `.lean`) |
| Spec docs (`PROOF_1C_D8.md`, `PLAN_1C.md`, `CRITIQUE_1C.md`) | `sha256sum -c *.sha256` | **PASS** (3/3 OK) |

Completeness & cleanliness checks:
- Exact `.lean` counts match manifest entries (`cckp43`: 7, `ld3`: 10, `ld10`: 6, `ld8`: 20; total 43 modules).
- Zero `.olean`, `.ilean`, or `.c` files present anywhere under `STRC6/{cckp43,ld3,ld10,ld8}`.

---

## 2. Clean Isolated Rebuild from Scratch (`/tmp/ld8v`) & `.olean` Reproducibility

Only `.lean` source files from `CCKP43` (7), `LD3` (10), `LD10` (6), and `LD8` (20) were copied into a fresh `/tmp/ld8v/{CCKP43,LD3,LD10,LD8}/` directory. All 43 modules were compiled sequentially in topological DAG order via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /tmp/ld8v -o /tmp/ld8v/<Pkg>/<Mod>.olean /tmp/ld8v/<Pkg>/<Mod>.lean` with `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld8v"` (no `/tmp/cckp43`, `/tmp/ld3`, `/tmp/ld10`, or `/tmp/ld8` on `LEAN_PATH`).

- **Upstream dependencies:** All 23 modules (`CCKP43` 7/7, `LD3` 10/10, `LD10` 6/6) compiled with `rc=0` on the first attempt (`need=600`, zero rc 75 / rc 137 retries).
- **`LD8` modules (20/20):** Every module compiled with `rc=0`, `0` errors, and `0` warnings (`need=600`):

| # | Module | Wall | Output `.olean` Size | Build Log | `OLEAN_HASHES_build.sha256` |
|---:|---|---:|---:|---|---|
| 1 | `LD8.CommonP3u` | 3s | 471,048 B | 0 lines | **OK (exact match)** |
| 2 | `LD8.P5FreeConn` | 4s | 1,246,336 B | 0 lines | **OK (exact match)** |
| 3 | `LD8.P5Free` | 2s | 715,272 B | 0 lines | **OK (exact match)** |
| 4 | `LD8.CaseU_Le2_Tools` | 4s | 1,158,984 B | 0 lines | **OK (exact match)** |
| 5 | `LD8.CaseU_Le2_D8` | 4s | 2,247,752 B | 0 lines | **OK (exact match)** |
| 6 | `LD8.CaseU5_SumExact` | 4s | 1,736,824 B | 0 lines | **OK (exact match)** |
| 7 | `LD8.CaseU5_N43` | 11s | 2,225,656 B | 0 lines | **OK (exact match)** |
| 8 | `LD8.CaseU5_N2` | 11s | 2,096,960 B | 0 lines | **OK (exact match)** |
| 9 | `LD8.CaseU5_D8` | 4s | 1,945,616 B | 0 lines | **OK (exact match)** |
| 10 | `LD8.ExtR3` | 4s | 1,164,416 B | 0 lines | **OK (exact match)** |
| 11 | `LD8.FiveVertGe7` | 3s | 1,286,240 B | 0 lines | **OK (exact match)** |
| 12 | `LD8.CaseU3_Tools` | 5s | 1,332,680 B | 0 lines | **OK (exact match)** |
| 13 | `LD8.CaseU3_D8` | 14s | 1,861,184 B | 0 lines | **OK (exact match)** |
| 14 | `LD8.CaseU4_Tools_D8` | 5s | 1,319,440 B | 0 lines | **OK (exact match)** |
| 15 | `LD8.CaseU4_Cases_D8` | 4s | 2,232,152 B | 0 lines | **OK (exact match)** |
| 16 | `LD8.CaseU4_K2_2K1_D8` | 11s | 4,437,712 B | 0 lines | **OK (exact match)** |
| 17 | `LD8.CaseU4_Algebra_D8` | 14s | 4,474,328 B | 0 lines | **OK (exact match)** |
| 18 | `LD8.CaseU4_D8` | 1s | 260,072 B | 0 lines | **OK (exact match)** |
| 19 | `LD8.Main` | 2s | 180,960 B | 3 `#print axioms` lines | **OK (exact match)** |
| 20 | `LD8.Sanity` | 4s | 1,517,464 B | 5 `#print axioms` lines | **OK (exact match)** |

**Reproducibility Result:** **20/20 bit-for-bit identical** to `STRC6/ld8/OLEAN_HASHES_build.sha256` (`sha256sum -c`: all 20 `OK`).

---

## 3. Axiom Audit, Hygiene Grep, and Artifact Cleanliness

### 3.1 Axiom Audit (`AuditTypes.lean`)

All 31 declarations listed in `BUILD_REPORT.md` §3, plus 13 additional exported `LD8` helper/case theorems (44 `LD8.*` declarations total) and 6 independent specification wrappers (`AuditLD8.spec_*`), were audited via `#print axioms` in `/tmp/ld8v/AuditTypes.lean` (`rc = 0` via the Lean runner):

- **Headline & sharpness/non-vacuity theorems (8/8):**
  - `LD8.c6free_strongClique_le_d8`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.c6free_strongClique_le_maxDegree_d8`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.c6free_strongClique_le_fin_d8`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.hairyK5Delta_sharp`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.hairyK5Delta8_concrete`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.hairyK5Delta9_concrete`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.empty_graph_nonvacuity_d8`: `[propext, Classical.choice, Quot.sound]`
  - `LD8.extR3_F1_nonvacuity`: `[propext, Classical.choice, Quot.sound]`
- **Exported barrier, classification, and case theorems (36/36):**
  `case_U_le_2_d8`, `case_U_eq_3_d8`, `case_U_eq_4_d8`, `case_U_eq_5_d8`, `case_U_eq_5_d8_of_del0`, `u4_algebraic_d8`, `u4_algebraic_d8_core`, `extR3_F1_props`, `extR3_F2_props`, `extR3_vertex_cover_criterion`, `classify_five_vert_ge7_edges`, `p5free_card_edges_le`, `c6free_neighbor_p5free`, `c6free_neighbor_edges_le`, `conn_p5free_edges_le_card`, `delGraph_edges_le_h8`, `c6free_card_edges_le_h8`, `c6free_bipartite_NR_bound`, `c6free_R_card_one_p3free`, `P3_plus_u_C6`, `p3_plus_u_trigger`, `u3_accounting_exact`, `u3_k2_join_3k1_d8`, `u3_k4_pendant_d8`, `exists_unique_comp_five_of_del_ge7`, `u4_k2_2k1_contra`, `u4_p4_contra`, `u4_2k2_contra`, `u4_4k1_contra`, `u5_compl_nbr_sum_bound_exact`, `u5_case_B_card_one_p3u`, `u5_case_B_ge2_N4`, `u5_case_B_ge2_N3`, `u5_case_B_ge2_N2_ord2`, `u5_case_B_ge2_N2_ord3`, `u5_case_B_card_ge_two_d8` — **all 36 exclusively `[propext, Classical.choice, Quot.sound]`**.
- **Independent spec wrappers (6/6):** `spec_theorem1C_general`, `spec_theorem1C_maxDegree`, `spec_theorem1C_fin`, `spec_theorem1C_sharp`, `spec_empty_type`, `spec_custom_decidable_k3` — **all 6 exclusively `[propext, Classical.choice, Quot.sound]`**.

### 3.2 Static Hygiene Grep & Artifact Check

- Regex grep over `STRC6/ld8/src/LD8/*.lean` for `\b(sorry|admit|native_decide|axiom|implemented_by|extern|opaque|unsafe|partial|set_option|interval_cases|ofReduceBool|trustCompiler)\b|local instance|attribute \[instance\]|^import Mathlib$|Mathlib\.Tactic|#eval|#reduce`: **`0` hits** (even in comments/docstrings; broader substring check only matched the English word "external" in two docstrings).
- `#print` occurrences: only `#print axioms` at the end of `LD8/Main.lean` (3 lines) and `LD8/Sanity.lean` (5 lines).
- `instance` declarations in `LD8`: only computable `DecidableRel (hairyK5Delta Δ).Adj` (`Sanity.lean:30`) and `DecidableRel f1Witness6.Adj` (`Sanity.lean:277`); zero `local instance`, zero `attribute [instance]`.
- `decide` occurrences in `LD8`: only tiny ground arithmetic (`Nat.choose k 2` for `k ≤ 5`, `exP5 k` for `k ≤ 10`, `8 ≤ 8`, `h8` table entries) and tiny `Fin 0` / `Fin 6` finite checks in `Sanity.lean`; zero large-type kernel `decide`.
- Upstream hygiene grep over `CCKP43`, `LD3`, `LD10`: `0` code hits (only one docstring mention of `interval_cases` in `LD3/KST.lean:4`).
- `.olean` files inside `STRC6/ld8`: **`0`**.
- Module LOC check: all 20 modules are `37..421` LOC (`6406` total LOC); `CaseU4_Tools_D8`, `CaseU4_Cases_D8`, `CaseU4_K2_2K1_D8`, and `CaseU4_Algebra_D8` do NOT import `LD10.CaseU4_K3` (only the 37-LOC dispatcher `CaseU4_D8` does).

---

## 3b. Intermediate Finite-Classification Lemmas, Forks, and `CRITIQUE_1C.md` Fix Audit

Every intermediate finite-classification module — especially those that compiled rapidly (2–5s) — was read line by line and checked against `PROOF_1C_D8.md` to confirm zero vacuity, zero hidden weakening, and full application of `CRITIQUE_1C.md` §8 fixes:

| Module / Lemma | What It Actually States & Proves | Non-Vacuous & Matches `PROOF_1C_D8`? | Why Fast Compile? |
|---|---|---|---|
| `P5FreeConn.lean` (`conn_p4free_edges_le_pred`, `conn_p5free_edges_le_card`) | Exact `IsP4Free`/`IsP5Free` (`Nodup` simple paths); for connected `P₅`-free `K` with `5 ≤ Fintype.card W`, `K.edgeFinset.card ≤ Fintype.card W` via direct walk induction (`exists_adj_crossing`, `walk_first_hit_pair`, `CRITIQUE_1C` `MINOR-4`). | **YES** (exact Lemma C1). | Elementary `Finset` + `omega`, no heavy tactics (4s). |
| `P5Free.lean` (`p5free_card_edges_le`, `c6free_neighbor_p5free`, `c6free_neighbor_edges_le`) | `exP5 d := 6 * (d / 4) + (d % 4).choose 2`; superadditivity + component sum proves `G₀.edgeFinset.card ≤ exP5 (Fintype.card W)` for any `P₅`-free `G₀`; direct `F.neighborFinset v` typing (`MINOR-3`). | **YES** (exact Lemma C2). | Small 197-LOC file with `Finset.card_bij` + `omega` (2s). |
| `CaseU_Le2_Tools.lean` & `CaseU_Le2_D8.lean` (`c6free_bipartite_NR_bound`, `c6free_R_card_one_p3free`, `c6free_card_edges_le_h8`, `case_U_le_2_d8`) | Corrected `PDREV` 3-way disjunction `eNR ≤ 2*r ∨ eNR + 4 ≤ d + 2*r ∨ eNR + 1 ≤ d + r`; addition-form `|R| = 1` `P₃`-free bound (`MINOR-3`); sharp `h8 = (0,3,10,14,22,30)` for `n ≤ 2t + 1` (`t ≤ 5`); closes `|U| ≤ 2` at `8 ≤ Δ`. | **YES** (exact Lemmas C3–C5, Thm C6). | Clean arithmetic case splits + `omega` (4s each). |
| `ExtR3.lean` (`ExtR3Props`, `extR3_vertex_cover_criterion`, `extR3_F1_props`, `extR3_F2_props`) | `ExtR3Props H C₀` requires (i) `p5_on_triple`, (ii) `no_two_cover` (`|K| ≤ 2` misses an `H`-edge in `C₀`), (iii) `p4_from_non_p5_pair`. `extR3_vertex_cover_criterion` derives `False` from ANY `s(u, x) ∈ S` with `u, x ∉ C₀, u ≠ x`. Both `extR3_F1_props` and `extR3_F2_props` prove all 3 fields on explicit `P₄`/`P₅` witnesses. | **YES** (exact Lemmas C7–C8; `ExtR3Props` uses an even cleaner equivalent formulation of Property (2) and is proved non-vacuously on `F₁`/`F₂`). | Direct 5-element case elimination (`rcases`) (4s). |
| `FiveVertGe7.lean` (`IsK4Pendant`, `IsK2Join3K1`, `classify_five_vert_ge7_edges`) | Both `IsK4Pendant` and `IsK2Join3K1` explicitly include `(H.induce (C₀ : Set V)).edgeFinset.card = 7` (`MAJOR-2` applied; zero `Finset.card_eq_five`). `classify_five_vert_ge7_edges` takes ONLY `C₀.card = 5` and `7 ≤ (H.induce C₀).edgeFinset.card`, and outputs `IsK4Pendant ∨ IsK2Join3K1 ∨ ContainsF1 ∨ ContainsF2` via complement-degree dichotomy (`≥3`, `0`, all `{1,2}`). | **YES** (exact Lemma C9; verified non-weakened by Tamper Test 5 below). | Pure complement-degree algebra, no brute force (3s). |
| `CaseU3_Tools.lean` & `CaseU3_D8.lean` (`exists_unique_comp_five_of_del_ge7`, `u3_accounting_exact`, `u3_k2_join_3k1_d8`, `u3_k4_pendant_d8`, `case_U_eq_3_d8`) | Extracts unique 5-vertex component `C₀` when `|U| = 3` and `|E(H - U)| ≥ 7`; exact accounting; `K₂ ∨ 3K₁` forms 5-vertex cover `U ∪ {v₁, v₂}` and calls `case_U_eq_5_d8_of_del0`; `F₁`/`F₂` exhibit an `I₀`-incident `H`-edge from `u ∈ U` contradicting `extR3_vertex_cover_criterion`; `K₄ + pendant` forces `Δ = 8`, `|N_G(u) ∩ K₄| ≥ 3`, closing by `C₆`. | **YES** (exact Thm C11; cleaner than prose for `K₂ ∨ 3K₁` and `ExtR3`, zero weakening). | `CaseU3_D8` takes 14s. |
| `CaseU4_Tools_D8`, `CaseU4_Cases_D8`, `CaseU4_K2_2K1_D8`, `CaseU4_Algebra_D8`, `CaseU4_D8` | `CaseU4_D8` splits `compHalfSum = 0` vs `= 1`, routing `K₃` to `LD10.case_U_eq_4_k3_killer (7 ≤ Δ)` and `e(H[C₀]) ≤ 2` to `u4_algebraic_d8`. `u4_algebraic_d8` normalizes `C₀` (`e=0 → ∅`, `e=1 → {a,b}`, `e=2 → P₃`) and exhaustively eliminates all `G[U]` with `|E(G[U])| ≤ 3` (`4K₁`, `K₂+2K₁`, `2K₂`, `P₄`, `P₃+u`) using `C₆`-freeness, `K₃,₃`-free arrow-counting, and `p3_plus_u_trigger`. | **YES** (proves exact Thm C15 `case_U_eq_4_d8` at `8 ≤ Δ` with zero extra hypotheses; replaces Lemma C14's `B_ok` center rule with direct structural elimination of all 4-vertex graphs of `≤ 3` edges — zero weakening). | Split across 5 small modules (1–14s each). |
| `CaseU5_SumExact`, `CaseU5_N43`, `CaseU5_N2`, `CaseU5_D8` | Exact double counting (`u5_compl_nbr_sum_bound_exact`); `|B| = 1` `P3+u` closure (`u5_case_B_card_one_p3u`); `|B| ≥ 2` exhaustive closure for `|N| = 4`, `|N| = 3`, `|N| = 2` (`e_c = 0` and `e_c = 1` via `CRITIQUE_1C` shortcut `r₁ ∈ B, e_{r₁} = 0`); `case_U_eq_5_d8_of_del0` and `case_U_eq_5_d8`. | **YES** (exact Lemmas C16–C17, Thm C18). | Split across 4 modules (4–11s each). |

### Fork-vs-Origin & `BUILD_PROGRESS.md` Deviation Audit
1. **`LD8/Main.lean` vs `LD10/Main.lean`:** Identical three pure-Mathlib theorem shapes, lowered from `10 ≤ Δ` to `8 ≤ Δ`; dispatches `|U| ≤ 2`, `|U| = 3`, `|U| = 4`, `|U| = 5` to `LD8` modules; preserves `DecidableRel` isolation cleanly via `convert (G.degree_le_maxDegree v).trans hmax; rfl`. **No weakening.**
2. **`LD8/Sanity.lean` vs `LD10/Sanity.lean`:** Lowers `hairyK5Delta_sharp` to `8 ≤ Δ`, adds `hairyK5Delta8_concrete` (`Fin 25`, `|C| = 30`), `hairyK5Delta9_concrete` (`Fin 30`, `|C| = 35`), `empty_graph_nonvacuity_d8` (`Fin 0`), and `extR3_F1_nonvacuity` (`Fin 6`). *Minor observation:* in `extR3_F1_nonvacuity`, `Sanity.lean` defines a computable `DecidableRel f1Witness6.Adj` (inside `ClassicalSanity` bridged via `convert`) and proves `hdel0` directly from `∀ z : Fin 6, z ∉ f1C₀ → z = 5` rather than calling `extR3_vertex_cover_criterion` (which is nevertheless exercised non-trivially in `CaseU3_D8.lean:371`); `extR3_F1_props` and `case_U_eq_5_d8_of_del0` are both exercised cleanly with zero `DecidableRel` diamond. **No weakening.**
3. **`LD8/CaseU5_SumExact.lean` vs `LD10/CaseU5_SumBound.lean`:** Imports `LD10.CaseU5_SumBound` verbatim and strengthens `u5_compl_nbr_sum_bound_strong` by keeping `+ 2 * ∑ r ∈ R, ex r` and exact `nonEdgeCount G R R`. **Strictly stronger.**
4. **`LD8/CaseU3_Tools.lean` (`u3_accounting_exact`) vs `LD3/CaseU4.lean` (`k3_u4_accounting`):** Exact adaptation from `|U| = 4` to `|U| = 3, |C₀| = 5`. **No weakening.**
5. **`BUILD_PROGRESS.md` deviations:** Further split from 13 to 20 modules (all `≤ 421` LOC, complying with `MAJOR-1`), and structural elimination of `|U| = 4` (`CaseU4_*`) and `|U| = 3` (`u3_k2_join_3k1_d8`, `u3_extR3_contra`, `u3_k4_pendant_d8`). All deviations strictly preserve or strengthen the exported barrier theorems; **zero weakening** anywhere.

---

## 4. Statement Fidelity Audit (Exact Elaborated Statements)

### 4.1 Exact Elaborated Signatures Printed by Lean 4 (`AuditTypes.lean`)

```lean
@LD8.c6free_strongClique_le_d8.{u_1} : ∀ {V : Type u_1} [inst : Fintype.{u_1} V] (G : SimpleGraph.{u_1} V)
  [inst_1 : DecidableRel.{u_1 + 1, u_1 + 1} (SimpleGraph.Adj.{u_1} G)] {Δ : ℕ},
  LE.le.{0} 8 Δ →
    LE.le.{0} (SimpleGraph.maxDegree.{u_1} G) Δ →
      (¬∃ u p, SimpleGraph.Walk.IsCycle.{u_1} p ∧ Eq.{1} (SimpleGraph.Walk.length.{u_1} p) 6) →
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
              LE.le.{0} (Finset.card.{u_1} C) (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 5 Δ) 10)

@LD8.c6free_strongClique_le_maxDegree_d8.{u_1} : ∀ {V : Type u_1} [inst : Fintype.{u_1} V] (G : SimpleGraph.{u_1} V)
  [inst_1 : DecidableRel.{u_1 + 1, u_1 + 1} (SimpleGraph.Adj.{u_1} G)],
  LE.le.{0} 8 (SimpleGraph.maxDegree.{u_1} G) →
    (¬∃ u p, SimpleGraph.Walk.IsCycle.{u_1} p ∧ Eq.{1} (SimpleGraph.Walk.length.{u_1} p) 6) →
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
            LE.le.{0} (Finset.card.{u_1} C)
              (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 5 (SimpleGraph.maxDegree.{u_1} G)) 10)

@LD8.c6free_strongClique_le_fin_d8 : ∀ {N Δ : ℕ} (G : SimpleGraph.{0} (Fin N))
  [inst : DecidableRel.{1, 1} (SimpleGraph.Adj.{0} G)],
  LE.le.{0} 8 Δ →
    LE.le.{0} (SimpleGraph.maxDegree.{0} G) Δ →
      (¬∃ u p, SimpleGraph.Walk.IsCycle.{0} p ∧ Eq.{1} (SimpleGraph.Walk.length.{0} p) 6) →
        ∀ (C : Finset.{0} (Sym2.{0} (Fin N))),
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
              LE.le.{0} (Finset.card.{0} C) (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 5 Δ) 10)

LD8.hairyK5Delta_sharp : ∀ (Δ : ℕ),
  LE.le.{0} 8 Δ →
    Eq.{1} (SimpleGraph.maxDegree.{0} (LD8.hairyK5Delta Δ)) Δ ∧
      (¬∃ u p, SimpleGraph.Walk.IsCycle.{0} p ∧ Eq.{1} (SimpleGraph.Walk.length.{0} p) 6) ∧
        (∀ (e : Sym2.{0} (Fin (HMul.hMul.{0, 0, 0} 5 (HSub.hSub.{0, 0, 0} Δ 3)))),
            Membership.mem.{0, 0} (LD8.hairyK5DeltaEdges Δ) e →
              Membership.mem.{0, 0} (SimpleGraph.edgeSet.{0} (LD8.hairyK5Delta Δ)) e) ∧
          (∀ (e₁ : Sym2.{0} (Fin (HMul.hMul.{0, 0, 0} 5 (HSub.hSub.{0, 0, 0} Δ 3)))),
              Membership.mem.{0, 0} (LD8.hairyK5DeltaEdges Δ) e₁ →
                ∀ (e₂ : Sym2.{0} (Fin (HMul.hMul.{0, 0, 0} 5 (HSub.hSub.{0, 0, 0} Δ 3)))),
                  Membership.mem.{0, 0} (LD8.hairyK5DeltaEdges Δ) e₂ →
                    ∀ (he₁ : Membership.mem.{0, 0} (SimpleGraph.edgeSet.{0} (LD8.hairyK5Delta Δ)) e₁)
                      (he₂ : Membership.mem.{0, 0} (SimpleGraph.edgeSet.{0} (LD8.hairyK5Delta Δ)) e₂),
                      LE.le.{0}
                        (SimpleGraph.edist.{0} (SimpleGraph.lineGraph.{0} (LD8.hairyK5Delta Δ)) (Subtype.mk.{1} e₁ he₁)
                          (Subtype.mk.{1} e₂ he₂))
                        2) ∧
            Eq.{1} (Finset.card.{0} (LD8.hairyK5DeltaEdges Δ)) (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 5 Δ) 10) ∧
              LE.le.{0} (Finset.card.{0} (LD8.hairyK5DeltaEdges Δ))
                (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 5 (SimpleGraph.maxDegree.{0} (LD8.hairyK5Delta Δ))) 10)
```

### 4.2 Side-by-Side Comparison Against Target Theorem 1C

| Requirement of Theorem 1C | Elaborated `LD8` Statement | Verdict |
|---|---|---|
| Arbitrary finite simple graph `G = (V, E)` | `{V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]` (universe-polymorphic, caller-supplied `[DecidableRel G.Adj]`; specialized to `Fin N` in `_fin_d8`) | **EXACT MATCH** |
| Maximum degree `≤ Δ`, `Δ ≥ 8` | `8 ≤ Δ` and `G.maxDegree ≤ Δ` (and `8 ≤ G.maxDegree` in `_maxDegree_d8`) | **EXACT MATCH** |
| `C₆`-free (no subgraph `C₆`, chords allowed) | `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6` (exact Mathlib simple 6-cycle) | **EXACT MATCH** |
| Strong clique `C ⊆ E(G)` (edges pairwise at `lineGraph` distance `≤ 2`) | `(C : Finset (Sym2 V))`, `∀ e ∈ C, e ∈ G.edgeSet`, `∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ he₁ he₂, G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` | **EXACT MATCH** |
| Bound `|C| ≤ 5(Δ - 2)` with zero `ℕ`-subtraction traps | `C.card ≤ 5 * Δ - 10`; since `8 ≤ Δ`, `5 * Δ ≥ 40 ≥ 10` and `5 * Δ - 10 = 5 * (Δ - 2)` identically in `ℕ` (verified via `spec_theorem1C_*` in `AuditTypes.lean`) | **EXACT MATCH** |
| Sharpness for every `Δ ≥ 8` including `Δ = 8, 9` | `LD8.hairyK5Delta_sharp` proves `∀ Δ, 8 ≤ Δ → maxDegree = Δ ∧ C₆-free ∧ strong clique ∧ card = 5 * Δ - 10`; concrete `hairyK5Delta8_concrete` (`Fin 25`, `maxDegree = 8`, `|C| = 30`) and `hairyK5Delta9_concrete` (`Fin 30`, `maxDegree = 9`, `|C| = 35`); independently wrapped in `spec_theorem1C_sharp` | **EXACT MATCH** |
| Pure Mathlib head symbols, no extra hypotheses, non-vacuity | Zero custom definitions in headline types; does NOT assume `Nonempty V`, connectedness, maximality of `C`, or `G.maxDegree = Δ`; independently instantiated on `Empty`, `Fin 0`, `Fin 3` (`K₃` with custom computable `DecidableRel`), and `hairyK5Delta Δ` | **EXACT MATCH** |

---

## 5. Tamper Tests (Isolated Copies in `/tmp/ld8v/tamper/`)

All tamper tests were executed on modified copies inside `/tmp/ld8v/tamper/` via the Lean-only runner (`/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 ... lean -j1 -M 3000 -s 65536`), leaving `/tmp/ld8v/{CCKP43,LD3,LD10,LD8}` and the workspace untouched:

| ID | Tamper Mutation | Expected | Observed Result |
|---|---|---|---|
| **T1** | `5 * Δ - 10` → `4 * Δ - 10` in `LD8/Main.lean` | Fail | **FAIL (`rc=1`)** — `Type mismatch` at `Main.lean:31,33,35` |
| **T2a** | `8 ≤ Δ` → `7 ≤ Δ` in `LD8/Main.lean` | Fail | **FAIL (`rc=1`)** — `Application type mismatch` at `Main.lean:31,33,35` |
| **T2b-1** | `8 ≤ Δ` → `7 ≤ Δ` in `LD8/CaseU_Le2_D8.lean` | Fail | **FAIL (`rc=1`)** — `omega could not prove the goal` at `CaseU_Le2_D8.lean:309,313,316` (`|U| = 0, 1, 2` all tight at `Δ = 8`) |
| **T2b-2** | `8 ≤ Δ` → `7 ≤ Δ` in `LD8/CaseU3_D8.lean` | Fail | **FAIL (`rc=1`)** — type mismatch on `case_U_eq_5_d8_of_del0`/`u3_accounting_exact` AND internal `omega could not prove the goal` at `CaseU3_D8.lean:389` (`3*7 + 6 = 27 > 25`) |
| **T2b-3a** | `8 ≤ Δ` → `7 ≤ Δ` in `LD8/CaseU4_Algebra_D8.lean` | Fail | **FAIL (`rc=1`)** — `omega could not prove the goal` at `CaseU4_Algebra_D8.lean:67,83,93` |
| **T2b-3b** | `8 ≤ Δ` → `7 ≤ Δ` in `LD8/CaseU4_D8.lean` | Fail | **FAIL (`rc=1`)** — `Application type mismatch` at `CaseU4_D8.lean:27,33` |
| **T2b-4** | `8 ≤ Δ` → `7 ≤ Δ` in `LD8/CaseU5_D8.lean` | Fail | **FAIL (`rc=1`)** — `omega could not prove the goal` at `CaseU5_D8.lean:182,210` (`p3_plus_u_trigger` and `u5_p3weak_trigger` both tight at `Δ = 8`) |
| **T3a** | Drop `hC6_raw` (`C₆`-free hypothesis) in `LD8/Main.lean` | Fail | **FAIL (`rc=1`)** — `Unknown identifier hC6_raw` & downstream mismatches at `Main.lean:53,75,89` |
| **T3b** | Drop `hC_dist` (`lineGraph.edist ≤ 2`) in `LD8/Main.lean` | Fail | **FAIL (`rc=1`)** — `Unknown identifier hC_dist` at `Main.lean:56` |
| **T4** | Replace proof of `c6free_strongClique_le_d8` with `sorry` | Flagged | **FLAGGED** — Lean warns `declaration uses 'sorry'`; `#print axioms` reports `sorryAx` on all 3 main theorems; hygiene grep flags line 54 |
| **T5a** | Weaken `classify_five_vert_ge7_edges` conclusion to `... ∨ True` (`FiveVertGe7` `rc=0`, `CaseU3_Tools` `rc=0`), recompile `CaseU3_D8` | Fail | **FAIL (`rc=1`)** — `CaseU3_D8.lean:396: Application type mismatch` (`ContainsF2 H C₀ ∨ True` vs `ContainsF2 H C₀`) |
| **T5b** | Weaken `IsK4Pendant` by dropping `edgeFinset.card = 7` (undoing `MAJOR-2`; `FiveVertGe7` `rc=0`, `CaseU3_Tools` `rc=0`), recompile `CaseU3_D8` | Fail | **FAIL (`rc=1`)** — `CaseU3_D8.lean:120: Tactic rcases failed` (downstream `u3_k4_pendant_d8` strictly depends on `edgeFinset.card = 7`) |
| **T5c** | Omit `ContainsF2 H C₀` from `classify_five_vert_ge7_edges` | Fail | **FAIL (`rc=1`)** — `FiveVertGe7.lean:358,413` fails (4-way classification is genuinely tight) |

**Tamper Suite Result:** **13/13 PASS** (every adversarial mutation failed compilation or was immediately caught by `#print axioms` + hygiene grep).

---

## 6. Post-Verification Integrity Check

- Re-verified `sha256sum -c` on `STRC6/cckp43/HASHES.sha256`, `STRC6/ld3/HASHES.sha256`, `STRC6/ld10/HASHES.sha256`, `STRC6/ld8/HASHES.sha256`, `PROOF_1C_D8.md.sha256`, `PLAN_1C.md.sha256`, and `CRITIQUE_1C.md.sha256`: **ALL OK** (read-only discipline strictly preserved).
- Verified `0` `.olean` files anywhere in `STRC6/{cckp43,ld3,ld10,ld8}`.
- Only files written outside `/tmp/ld8v/`: `STRC6/ld8/VERIFY_1C.md` and `STRC6/ld8/VERIFY_1C.md.sha256`.

Verdict: PASS
