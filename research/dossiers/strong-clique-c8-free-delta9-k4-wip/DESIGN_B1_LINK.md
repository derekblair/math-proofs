Neon design for the K4D9 (4,3) link; not a proof; native review pending

# Phase B1 Link Design: the Δ = 9 (4,3)-Cell Proof (`K4D9G.*` → `K4D9F.OpenCell9 G C hC 4 3`)

## Executive Summary

This document specifies the complete, file-by-file Lean 4 port and architecture linking the existing Δ = 9 (4,3) certificate leaves (`K4D9P.V.*`, 4,887 CertX vectors + `K4D9P.K25.Final.not_hyp`, 1 R6 vector) to the target cell theorem `K4D9F.OpenCell9 G C hC 4 3` (`k4d9/lean_probe/src/K4D9F/MainC.lean:20-24`) and standalone `K4D9G.Cell43.cell43_d9` (Δ = 9 analogue of `K4D10G.Cell43.cell43_d10`, `|C| ≤ 42`).

Key verified findings and architectural improvements over a literal K4D10G port:
- **Exact filter equivalence (0 discrepancies):** `exp01/sweep43_r6.py`'s `ext4_ok` is bit-for-bit identical to `K4D9P.UCyc.closesU` on all 198 `(E, r)` classes (`E ∈ 0..17`, `r ∈ 0..10`) and all box vectors; `qh_analyse_q` is bit-for-bit identical to `K4D9P.QH.qhCert` across all 672 graphs of `Qs43`; there are **0 mixed Q-graphs** (every QH-closed `Q` closes all active `F` at its `E`).
- **5 canonical QH cores + sum-bound QH closure:** Across all `E = 10..17`, all 2,226 per-`E` minimal QH cores deduplicate to 638 distinct labelled 7-vertex masks belonging to **only 5 isomorphism classes** (`A ∈ {3, 4, 5}`). Because `4 * A ≤ 20 < 21 ≤ need` for all `E ∈ 10..16` and `4 * A ≤ 16 < 20 ≤ need` for `E = 17` (`A ≤ 4`), **every QH core closes via a 10-line pigeonhole lemma `job_qh_sum` (`4 * A < need`), completely independent of `F`, `closesU`, and `Cls`**. This cuts QH core modules from ~750 down to **15** and eliminates all 11 heaviest `Cls` modules at `E = 17`.
- **Single-step `Aut(F)` orbit reduction (`classOrbOK` / `job_orb`):** Checking `closesU F m || auts.any (orbs.contains (permVec m ·))` once per `(E, r)` class (in Core Lean `K4D9G.BoxB`, zero Mathlib) handles all 10,235 raw residual vectors from the 4,888 canonical orbit certificates (`4,887` `Comb.closed` + `1` `K25.Final.not_hyp`) uniformly via `Hyp.relabelU`.
- **Factored Q-classification + two-level private-import firewalls:** Factoring survivor-to-representative isomorphism proofs once per `E` (independent of `F`) eliminates ~6,000 duplicate isomorphism proofs and keeps every `Cell` / `Jobs` / `QT` module ≤ 100 leaves and ≤ 60–70 imports (with private `import` firewalls blocking transitive `V.*` / `M*` bloat). Total new link build: **~3,100 modules** (~2,850 Core Lean, ~250 Mathlib).

---

## (1) Top-Down Audit of `K4D10G.Cell43.cell43_d10` and Exact Δ = 9 Replacements

### 1.1 Dependency Chain of `cell43_d10`

The Δ = 10 proof chain flows top-down through 16 files in `k4d10/lean/src/K4D10G/Cell43/`, supported by 8 bridge files in `K4D10G/` and 3 generated trees (`QT`, `Jobs`, `Cell`):

| # | K4D10G File & Key Theorems | Role & Hypotheses | Δ = 10 Constants / Ranges / Data | Exact Δ = 9 Replacement (`K4D9G.*` / `K4D9P.*`) |
|---|---|---|---|---|
| 1 | `K4D10F/C43.lean:16-19` `cell43` | Thin private-import wrapper from `KGen` to `cell43_d10` | `G.degree v ≤ 10`, `C.card ≤ 49` | `K4D9F.C43.openCell9_43 : OpenCell9 G C hC 4 3` (private `import K4D9G.Cell43.Main`), plus standalone `cell43_d9` with `G.degree v ≤ 9`, `C.card ≤ 42` |
| 2 | `Cell43/Main.lean:20-32` `cell43_d10` | Discharges `cell43_core`'s three closers `C7`, `C6`, `C8` with `close7`, `close6`, `close8` | `hdeg ≤ 10`, `C.card ≤ 49`, `close8` fixed at `E = 13` | `K4D9G.Cell43.Main.cell43_d9` (`hdeg ≤ 9`, `C.card ≤ 42`): discharges `C7` (`10 ≤ E ≤ 17`, incl. `5+2`), `C6` (`10 ≤ E ≤ 15`, **with `hiso`**), `C8` (`10 ≤ E ≤ 13`, all 12 `5+3` graphs via `close53`) |
| 3 | `Cell43/MainCore.lean:24-146` `cell43_core`, `pr_inj`, `pr6_inj` | By contradiction (`50 ≤ C.card`); labels `U` (`uu`); builds `H0 : HypJ ... 0 [] (Fof6 (pat G uu)) (44 + |F| - E)`; relabels `U` to `REPS[r]` via `pattern_rep` + `HypJ.relabelU`; splits `E ≤ 12` (`closeLow`), `18 ≤ E` (`k7c_cell`), else `comp_shape` → `|W|=6` (`C6`), `|W|=7` (`C7`), `K5+K3` (`C8`) | `≤ 49` (contra `50 ≤ C.card`); `need = 44 + |F| - E`; `E ≤ 12` low cutoff; `13 ≤ E ≤ 17` (`C7`), `13 ≤ E ≤ 15` (`C6`), `E = 13` (`C8`, `K53`); `hW6` via `C(5,2) = 10 < 13` (`MainCore.lean:68-72`) | `≤ 42` (contra `43 ≤ C.card`); `need = 37 + |F| - E`; `E ≤ 9` low cutoff (`closeLow`, with `E ≤ 6` by `omega` and `E ∈ 7..9` by `cls_E_r`); `18 ≤ E` (`k7c_cell9` via `K4D9F.k7c_dense9`); **`comp_shape9` returns `(6 ≤ |Wset| ∧ |Wset| ≤ 7) ∨ (5+3 with 10 ≤ E ≤ 13)`** (fixes broken `hW6` at `E = 10`); `C6` gets `hiso_of ... 6` (`10 ≤ E ≤ 15`); `C7` covers `10 ≤ E ≤ 17` (absorbs `5+2` at `E = 10, 11`); `C8` covers `5+3` (`10 ≤ E ≤ 13`) using component pair masks `(qm5Of, qm3Of)` |
| 4 | `Cell43/Comp.lean:20-255` `Wset`, `avoid_le_del`, `comp_shape` | Decomposes `H − U` under `compHalfSum = 3`: `t = 3` (`|Wset| ≤ 7`), `t = 2+1` (forces `K5+K3` at `E ≥ 13`), `t = 1+1+1` (`E ≤ 9`, impossible) | `hE : 13 ≤ E`; `t = 2+1` forces `A.card = 5, B.card = 3`, both complete, `E = 13` | `K4D9G.Cell43.Comp.comp_shape9` with `hE : 10 ≤ E`: **(i)** `t = 3` proves `Wset C U = cset c0` (every vertex of a connected component of size `≥ 2` has an edge), hence `6 ≤ (Wset C U).card ∧ (Wset C U).card ≤ 7`; **(ii)** `t = 2+1` proves `c0.supp.ncard = 5` (since `n0 = 4 ⇒ E ≤ 6 + 3 = 9`), then either `c1.supp.ncard = 2` (`Wset = cset c0 ∪ cset c1`, so `(Wset C U).card = 7` — folded into case (i)!) OR `c1.supp.ncard = 3` (returns `A, B` with `A.card = 5, B.card = 3`, disjoint from `U` and each other, no `C`-edges between `A` and `B`, every `C`-edge avoiding `U` lies inside `A` or `B`, `∀ v ∈ A, ∃ w ∈ A, s(v,w) ∈ C`, `∀ v ∈ B, ∃ w ∈ B, s(v,w) ∈ C`, and `10 ≤ E ≤ 13`); **(iii)** `t = 1+1+1` still gives `E ≤ 9 < 10` (unchanged!) |
| 5 | `Cell43/Setup.lean:22-129` `sc_of`, `free_of`, `label`, `pat`, `gU_of`, `Fdeg_of`, `pattern_rep`, `HypJ.relabelU`, `HypJ.setQ` | Converts `IsStrongCliqueSet` / `IsC2kFree` to `SC` / `¬ C8 ⊑ G`; maps 64 `G[U]` patterns to 11 `REPS` via `S4`; provides `HypJ.relabelU` and `HypJ.setQ` | Uses `K4D10G.HypJ` (`deg ≤ 10`), imports `K4D10G.Q6` | Verbatim port to `K4D9G.Cell43.Setup` over `K4D9P.HypJ` (`deg ≤ 9`). `UP`, `Fof6`, `REPS`, `S4`, `pattern_rep` are 100% Δ-free and unchanged! |
| 6 | `Cell43/Pat.lean:16-67` `UP`, `Fof6`, `pix`, `gU_bool`, `Fdeg_bool`, `REPS`, `S4`, `pattern_bool`, `S4_ok`, `REPS_Fdeg`, `K53` | Core Lean concrete data for `U`-labelling (`REPS`: 11 atlas 4v graphs as non-edge lists) and `K53` | `REPS` (11 graphs, identical to `ATLAS[4]`), `K53` (only needed at `E = 13`) | Port `UP..REPS_Fdeg` verbatim to `K4D9G.Cell43.Pat` (Core Lean, importing `K4D9P.Check`). `K53` is no longer special-cased (subsumed by `Q53` mask representation on 5+3). Confirmed `REPS[r] == ATLAS[4][r]` for all `r = 0..10` (`gi = r + 8`) |
| 7 | `Cell43/Count.lean:19-187` `acct`, `count_gen`, `avoid_le_choose`, `hiso_of`, `wset_cover` | `acct`: `|C| ≤ (6 - |F|) + Σ nC + E`; `count_gen`: `E = popc n m` | 100% Δ-free (only uses `K4D10G.nC`, `K4D10C.popc`, `mem`) | Port verbatim to `K4D9G.Cell43.Count` over `K4D9P.nC` / `K4D9C.popc`. Add `count_53` (2-component corollary of `count_gen`: `E = popc 10 (qm5Of C eA) + popc 3 (qm3Of C eB)` when every `U`-avoiding `C`-edge lies in `A` or `B`) |
| 8 | `Cell43/K7.lean:17-98` `pairs_card`, `k7c_cell` | If `|Wset| = 7` and `18 ≤ E`, calls `K4D10M.K7.k7c ... 10 (by decide)` to get `C.card ≤ 49` | `hdeg ≤ 10`, `Δ = 10`, `C.card ≤ 49` | `K4D9G.Cell43.K7.k7c_cell9`: **10-line corollary of `K4D9F.k7c_dense9`** (`k4d9/lean_probe/src/K4D9F/Frame.lean:19-80`, already built and axiom-clean!), using `S ⊆ inK C (Wset C U)` so `18 ≤ E → 18 ≤ (inK C (Wset C U)).card → C.card ≤ 42` |
| 9 | `Cell43/CloseLow.lean:34-180` `closeLow` | Closes `0 ≤ E ≤ 12`, `0 ≤ r ≤ 10` via `noQ_close H cls_E_r` | `E ≤ 12`, `44 + |F| - E`, 143 arms (`13 × 11`) | `K4D9G.Cell43.CloseLow.closeLow`: `E ≤ 9`, `37 + |F| - E`. For `E ≤ 6`: single 8-line `close_cap_sum` (`∑ capU = 24 + 2|F| < 37 + |F| - E`, by `omega`, 0 `Cls` certs!). For `E ∈ {7, 8, 9}`: 33 arms (`3 × 11`) calling `noQ_close H cls_E_r` (`O_E_r = []`) |
| 10 | `Cell43/Close7.lean`, `Close7E13..17.lean` | Dispatches `13 ≤ E ≤ 17`, `r < 11` to `Cell.E<E>F<r>.q7` or `noQ_close` | `E ∈ 13..17`, `44 + |F| - E`, 5 files `Close7E13..17` | `K4D9G.Cell43.Close7` + 8 files `Close7E10..17` (`10 ≤ E ≤ 17`, `37 + |F| - E`). Note `Close7E17` does NOT split on `r` or import any `Cls` — it directly calls `classify7_17 H (by omega) hE hiso`! |
| 11 | `Cell43/Close6.lean:31-68` `close6` | Dispatches `13 ≤ E ≤ 15`, `r < 11` to `Cell.Q6E<E>F<r>.q6` or `noQ_close` | `13 ≤ E ≤ 15`, no `hiso` hypothesis | `K4D9G.Cell43.Close6.close6` (`10 ≤ E ≤ 15`, `37 + |F| - E`, **with `hiso : ∀ a < 6, ∃ b < 6, C.Adj (e a) (e b)`**), dispatching to `Cell.Q6E<E>F<r>.q6` (46 active pairs) or `noQ_close` (20 empty pairs) |
| 12 | `Cell43/Close8.lean:20-35` `close8` | Dispatches `E = 13, K53, r < 11` to `Jobs.job1464` (`r = 4`) or `noQ_close` | `E = 13`, single graph `K53` | `K4D9G.Cell43.Close8.close53`: takes `eA, eB : Nat → X`, `10 ≤ E ≤ 13`, `popc 10 (qm5Of C eA) + popc 3 (qm3Of C eB) = E`, `hisoB : ∀ b < 3, ∃ b' < 3, C.Adj (eB b) (eB b')`, dispatches `10 ≤ E ≤ 13`, `r < 11` to `Cell.Q53E<E>F<r>.q53` (24 active pairs) or `noQ_close` (20 empty pairs) |
| 13 | `K4D10G/{Box,UCyc,QH,QHSplit,QTree,QDefs,QGlue,Q6}.lean` | Core bridge lemmas (`HypJ`, `classOK`, `closesU`, `qhCert`, `QT`/`chkQ`/`PQ`, `qmOf`/`sorted_setup`/`core_close`, `go6`) | `deg ≤ 10`, `capU = 10 - (3 - dF)`, `free` uses `10`, raw `classOK` without `Aut(F)`, `go6` without degree sort | `K4D9P/{Box,UCyc,QH,QHSplit,QTree,QDefs,QGlue,Q6}.lean` already exist (verbatim Δ = 9 port, `deg ≤ 9`, `capU = 9 - (3 - dF)`). **New `K4D9G` extensions** add: `BoxB` (Core `classOrbOK`), `BoxExt` (`Hyp.relabelU`, `job_orb`, `job_qh_sum`, `core_iso_close`), `Q6Tree` (Core degree-sorted 6v `QT6`), `Q6Glue` (`exists_sorted6`, `iso_contra6`), `Q53` (`qm5Of`/`qm3Of`, component degree sorting) |
| 14 | `K4D10G/{QT,Jobs,Cell,V}/*` | Generated certs: `QT.E13..17`, `Jobs.J0..36`, `Cell.{Cls*,E*C*,E*G*,E*D,E*F*,Q6*}`, `V.V0..260` | 261 raw vectors (`V`), 697 per-`E` QH cores, 1,470 jobs (1,341 QH + 129 bad) | Reuse existing `K4D9P.V.*` (4,887 CertX vectors) + `K4D9P.K25.Final` (1 R6 vector). Emit new `K4D9G.{Core,QT,QT6,Jobs,Cell}`: **5** canonical QH cores (638 maps), `QT.E10..17` (two-level `S`+`Root`), `QT6.E10..15`, 110 `Cls` (`E = 7..16`), 1,389 bad jobs in 91–92 `Jobs.J*` modules (0 QH jobs needed!), factored `Iso7`/`Iso6`/`Iso53`, and 127 active `Cell` glue modules |

### 1.2 Exact Parameter Map (`REPS`, `need`, Active `(E, r)`, `Mreq`)

The 11 4-vertex graphs in `K4D10G.Cell43.Pat.REPS` match `networkx.graph_atlas_g()` (`ATLAS[4]`, atlas indices `gi = 8..18`) **edge-for-edge and vertex-for-vertex**:

| `r` | `gi` | `|F|` | `|Aut(F)|` | `capU` | `F` (exact `REPS[r]`) |
|---:|---:|---:|---:|---|---|
| 0 | 8 | 0 | 24 | `[6,6,6,6]` | `[]` |
| 1 | 9 | 1 | 4 | `[6,6,7,7]` | `[(2,3)]` |
| 2 | 10 | 2 | 2 | `[6,7,7,8]` | `[(1,3),(2,3)]` |
| 3 | 11 | 2 | 8 | `[7,7,7,7]` | `[(0,1),(2,3)]` |
| 4 | 12 | 3 | 6 | `[6,8,8,8]` | `[(1,2),(1,3),(2,3)]` |
| 5 | 13 | 3 | 6 | `[7,7,7,9]` | `[(0,3),(1,3),(2,3)]` |
| 6 | 14 | 3 | 2 | `[8,8,7,7]` | `[(0,1),(0,3),(1,2)]` |
| 7 | 15 | 4 | 2 | `[7,8,8,9]` | `[(0,3),(1,2),(1,3),(2,3)]` |
| 8 | 16 | 4 | 8 | `[8,8,8,8]` | `[(0,1),(0,3),(1,2),(2,3)]` |
| 9 | 17 | 5 | 4 | `[9,8,9,8]` | `[(0,1),(0,2),(0,3),(1,2),(2,3)]` |
| 10 | 18 | 6 | 24 | `[9,9,9,9]` | `[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]` |

With `need(F, E) = 43 - (6 - |F|) - E = 37 + |F| - E`, the exact residual census across `E = 0..17` is:

| `E` | `Σ|B|` | `Σ|R|` | `Σ|Orbits|` | `Mreq(E) = min max(m)` | Active `r` (`|O| > 0`) | Closure Route |
|---:|---:|---:|---:|---:|---|---|
| `0..6` | `0` | `0` | `0` | `–` | none (`0`) | `omega` (`∑ capU = 24 + 2|F| < need`) |
| `7` | `1` | `0` | `0` | `–` | none (`0`) | `CloseLow` (`cls_7_r`, `closesU`) |
| `8` | `5` | `0` | `0` | `–` | none (`0`) | `CloseLow` (`cls_8_r`, `closesU`) |
| `9` | `16` | `0` | `0` | `–` | none (`0`) | `CloseLow` (`cls_9_r`, `closesU`) |
| `10` | `41` | `2` | `2` | `8` | `4, 5` (`2`) | `Close7E10` (`93 C7 + 1 D52`), `Close6` (`14 C6`), `Close8` (`6 D53`) |
| `11` | `89` | `11` | `7` | `7` | `2, 3, 4, 5, 7` (`5`) | `Close7E11` (`71 C7 + 1 D52`), `Close6` (`9 C6`), `Close8` (`3 D53`) |
| `12` | `170` | `38` | `20` | `7` | `1, 2, 3, 4, 5, 6, 7` (`7`) | `Close7E12` (`44 C7`), `Close6` (`5 C6`), `Close8` (`2 D53`) |
| `13` | `295` | `109` | `52` | `6` | `0..7, 9, 10` (`10`) | `Close7E13` (`20 C7`), `Close6` (`2 C6`), `Close8` (`1 D53 = K5+K3`) |
| `14` | `475` | `238` | `102` | `6` | `0..10` (`11`) | `Close7E14` (`8 C7`), `Close6` (`1 C6`) |
| `15` | `721` | `440` | `169` | `6` | `0..10` (`11`) | `Close7E15` (`3 C7`), `Close6` (`1 C6 = K6`) |
| `16` | `1044` | `736` | `262` | `6` | `0..10` (`11`) | `Close7E16` (`1 C7 = C7_16_813`) |
| `17` | `1447` | `1152` | `377` | `5` | `0..10` (`11`) | `Close7E17` (all 10 `C7` QH-closed by `QT.E17` + `Core.All4` + `job_qh_sum`, **0 `Cls`, 0 `V`**) |
| `≥ 18` | `–` | `–` | `–` | `–` | – | `K4D9G.Cell43.K7.k7c_cell9` (`K4D9F.k7c_dense9`, Lemma K7C at Δ = 9) |

---

## (2) Filter Soundness Audit (`exp01/sweep43_r6.py` vs Lean `K4D9P`)

### 2.1 `ext4_ok` (`sweep43_r6.py:302-320`) vs `closesU` (`K4D9P/UCyc.lean:21-29`)

**Result: EXACT BIT-FOR-BIT IDENTITY (no stronger Lean lemma needed).**

Proof of equivalence:
1. `cap`: `sweep43_r6.py:368` sets `cap[x] = min(9, 9 - 3 + dF[x])`. Since `F ⊆ E(K_4)`, `dF[x] ≤ 3`, so `min(9, 6 + dF[x]) = 9 - (3 - dF[x]) = K4D9C.capU F x` (`K4D9P/Check.lean:38`).
2. `bounds_U` (`sweep43_r6.py:37-47`) vs `rB` (`K4D9P/Check.lean:40-46`): for `x ≠ y`, `c[(x,y)] = max(0, min(m[x], m[y]) - 2)` on `(x, y) ∈ F` equals `cSL F m x y` (truncated Nat subtraction); the triple-pigeonhole maximization over `v ∉ {x, y}` with `(x, v), (y, v) ∈ F` is identical (`max best (cSL x v + cSL y v - capU v)`).
3. `cyc4` (`sweep43_r6.py:302-308`) iterates `L ∈ {3, 4}` and computes `nc = 8 - L`:
   - When `L = 3`, `nc = 5 > 3 = L`, so `if nc < 0 or nc > L: continue` (`sweep43_r6.py:314`) **skips every triangle**.
   - When `L = 4`, `nc = 4 = L`, so `ex = 4 - len(fe) = len(ge)`: every cycle uses **all 4** pairs of the 4-cycle, sorted ascending, checking `all(rs[i] >= i + 1 for i in range(4))`.
   - `cyc4` for `L = 4` enumerates the 3 undirected 4-cycles on `{0,1,2,3}`; `uOrders` (`UCyc.lean:21`) enumerates all 6 directed 4-cycles starting at `0` (each undirected cycle twice; `rB` is symmetric). `1 ≤ slack1 (sortN rs)` (`K4D9P/Check.lean:57-61`) holds iff `∀ i < 4, rs[i] ≥ i + 1`.
4. **Exhaustive computational verification:** Checked on all 198 `(E, r)` classes (`E ∈ 0..17, r ∈ 0..10`) across all 4,303 box vectors: **0 mismatches**.
5. **Lean soundness:** Already proved in `K4D9P.UCyc.closesU_sound` (`k4d9/lean_probe/src/K4D9P/UCyc.lean:68-107`, ported verbatim from `K4D10G.UCyc` with `HypU.deg ≤ 9` via `K4D9P.World.XS_rB`).

### 2.2 `qh_analyse_q` (`sweep43_r6.py:322-345`) vs `qhCert` (`K4D9P/QH.lean:50-52`)

**Result: EXACT EQUIVALENCE ON ALL 672 `Qs43` GRAPHS (and strictly strengthened by `job_qh_sum`).**

Proof of equivalence:
1. For `q < 7` (`6v`): `qh_analyse_q` returns `(q, True)` (never skips). For `q = 8` (`5+3`) and `q = 7` (`5+2`), no component has `≥ 6` vertices, so `P6 = P7 = ∅`, `free = [0..2^q-1]`, `A = q`, and `(2^q-1, 2^q-1)` is a covering pair with no 6-path, returning `(q, True)` (never skips).
2. For connected `q = 7` graphs (`C7`, `E ∈ 10..17`):
   - `free` in `qh_analyse_q` is the exact set of subsets `S ⊆ {0..6}` containing no pair `{a, b}` joined by a 7-vertex path in `C[Q]`. This is identical to `Lf` in `qhCert 7 cq pw Lf A` (`QH.lean:51`: every `S ∉ Lf` has `hasP pw S S 7 = true`, where `pw` contains one verified 7-path per needed pair).
   - `A = max(x.bit_count() for x in free)` is identical to `Lf.all (fun S => decide (popc 7 S ≤ A))` (`QH.lean:52`).
   - `pok = False` iff for every `S, T ∈ free` with `S ∪ T` covering `cq` (`coverC cq S T = true`), there exist `a ∈ S, b ∈ T` with `a ≠ b` joined by a 6-vertex path (`p6_adj` is loopless because `paths_k_q` stores `s < x`, and symmetric so `j in range(i, len(free))` covers all ordered pairs `(S, T) ∈ Lf × Lf`). Supplying both orientations of each needed 6-path in `pw` satisfies `Lf.all (fun S => Lf.all (fun T => !coverC cq S T || hasP pw S T 6))` (`QH.lean:52`).
3. **Exhaustive computational verification:** Built exact `qhCert` witnesses `(pw, Lf, A)` for all 626 connected 7v graphs in `Qs43`: **0 mismatches** with `qh_analyse_q` (`386` QH-closed with `pok = False`, `240` open with `pok = True`; `max |pw| = 32`, `max |Lf| = 44`).
4. **Zero mixed Q-graphs & stronger sum-bound closure:** Every one of the 386 QH-closed 7v graphs has `A ≤ 5` (and for `E = 17`, `A ≤ 2`), whereas `Mreq(E) ∈ {8, 7, 7, 6, 6, 6, 6, 5}` for `E = 10..17`. Better yet, **even for the 638 minimal QH cores** found by `QTree`, every core has `A ≤ 5` (`A ≤ 4` for the 22 cores at `E = 17`), so `4 * A < need` holds unconditionally for ALL `F`! Thus we prove in `K4D9G.BoxExt`:
   ```lean
   theorem job_qh_sum {need : Nat} (H : HypJ G C uu e q cq F need)
       {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
       (hcert : qhCert q cq pw Lf A = true) (hsum : 4 * A < need) : False
   ```
   Proof: instantiate `H.toHyp [nC C uu 0, nC C uu 1, nC C uu 2, nC C uu 3]`; `qh_bound` gives `nC C uu u ≤ A` for each `u < 4`, so `∑_{u<4} nC C uu u ≤ 4 * A < need`, contradicting `H.big` by `omega`. This eliminates per-`(Q, F)` QH jobs completely.

### 2.3 Boundary Regimes (`E ≤ 9`, `E = 17`, `E ≥ 18`)

- **`E ≤ 9` (all 11 `F`, 110 classes):**
  - `E ∈ 0..6`: `∑_{x<4} capU F x = 24 + 2|F| ≤ 30 + |F| < 31 + |F| ≤ 37 + |F| - E = need` (empty box). Proved directly by a 10-line lemma `close_cap_sum` using `H.ncap` and `H.big`, needing **0 `Cls` certificates**.
  - `E ∈ 7..9`: total box vectors `1 + 5 + 16 = 22` across all 33 `(E, r)` classes; **all 22 are killed by `closesU`** (residual `[]`). Proved by 33 Core-Lean `decide +kernel` certificates `cls_E_r : classOrbOK F need [] = true` (packed into 3 tiny modules `Cls0..Cls2`) + `noQ_close`.
- **`E = 17` (7-vertex `Q`, all 10 connected graphs; no `6v`/`5+3`/`5+2` has 17 edges):**
  - Note `sweep43_r6.py:363` loops `range(10, 17)` and omits `e = 17`. Independent check of all 10 connected 7v graphs at `e = 17`: `C7_17_834` has `(A = 2, pok = False)`; `C7_17_835..843` all have `(A = 1, pok = False)`. On `Mreq(17) = 5` (attained at `r = 0, m = [5,5,5,5]`), all 10 are QH-skipped.
  - In Lean, `QT.E17` (with `MREQ = 5`) has `2,401` leaves, **`0` survivors**, and `22` cores (all `A ≤ 4`, matching `coreRep ∈ {0, 3, 4}`). `Close7E17` proves `False` directly for all `F` using `QT.E17.root` + `Core.All4` + `job_qh_sum` (`4 * 4 = 16 < 20 ≤ 20 + |F|`), requiring **0 `Cls` certs, 0 `Jobs`, and 0 `V` vectors**.
- **`E ≥ 18` (7-vertex `Q`, Lemma K7C):**
  - Since `C(6, 2) = 15 < 18`, `18 ≤ E` and `(Wset C U).card ≤ 7` force `(Wset C U).card = 7`. Every `U`-avoiding edge of `C` has both endpoints in `Wset C U`, so `18 ≤ (inK C (Wset C U)).card`. Calling `K4D9F.k7c_dense9` (`K4D9F/Frame.lean:19-80`, already built via `K4D10M.K7.k7c` at `Δ = 9`) immediately yields `C.card ≤ 42`, contradicting `43 ≤ C.card`. (Moreover, when discharging `K4D9F.OpenCell9 G C hC 4 3`, the 7-sparsity hypothesis `hsp` already gives `E ≤ 17` directly; using `k7c_cell9` gives the stronger standalone `cell43_d9`.)

---

## (3) `Aut(F)` Orbit Transport and the `Jobs` Layer

### 3.1 Why `HypJ.relabelU` Is Not Enough (Need `Hyp.relabelU`)

In `K4D10G/Cell43/Setup.lean:98-122`, `HypJ.relabelU` permutes `uu` on a `HypJ` (before fixing a specific vector `m`), preserving the sum `∑ nC C uu x ≥ need`. Inside a job, `dom_box` chooses a specific box vector `m` (`m_x ≤ nC C uu x`), giving `HH : Hyp G C uu e q cq F m`. To reduce `HH` to its `Aut(F)`-canonical representative `m' = canon(m)` where `m'[x] = m[σ(x)]` (`sweep43_r6.py:375`: `canon = min(tuple(m[p[i]] for i in range(4)) for p in auts)`), we need the **`Hyp`-level** relabelling lemma in `K4D9G.BoxExt`:

```lean
theorem Hyp.relabelU {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} {q : Nat} {cq F : List (Nat × Nat)} {m : List Nat}
    (H : Hyp G C uu e q cq F m) (σ : Nat → Nat)
    (hσ : ∀ a < 4, σ a < 4) (hinj : ∀ a < 4, ∀ b < 4, σ a = σ b → a = b)
    (hF : ∀ x < 4, ∀ y < 4, isF F x y = isF F (σ x) (σ y))
    (m' : List Nat) (hm : ∀ x < 4, m'.getD x 0 ≤ m.getD (σ x) 0) :
    Hyp G C (fun x => uu (σ x)) e q cq F m'
```

Proof sketch (15 lines, mirrors `Setup.lean:98-122`):
1. `image_perm4 σ hσ hinj` gives `Uset (fun x => uu (σ x)) = Uset uu`.
2. Therefore `((C.neighborFinset (uu (σ x))) \ Uset (fun y => uu (σ y))).card = ((C.neighborFinset (uu (σ x))) \ Uset uu).card ≥ m.getD (σ x) 0 ≥ m'.getD x 0` (using `H.nbig (σ x) (hσ x hx)` and `hm x hx`). Note the direction: `m'[x] = m[σ(x)]` uses `σ = p` **directly without inverting `p`**!
3. `gU`: `G.Adj (uu (σ x)) (uu (σ y)) ↔ isF F (σ x) (σ y) = false ↔ isF F x y = false` by `H.gU` and `hF`.
4. `uinj`, `ue` follow from `hσ`/`hinj`; `sc`, `free`, `deg`, `einj`, `cQ`, `cqlt`, `Fdeg` carry over unchanged.

### 3.2 Core-Lean Orbit Certificate (`K4D9G.BoxB`) and Uniform Job Combinator (`K4D9G.BoxExt`)

Rather than storing all 10,235 raw vectors `R` and repeating per-vector `Aut(F)` transport inside all 1,389 jobs, we fold `Aut(F)` quotienting into the per-`(E, r)` class certificate in a **Core-Lean-only** module `K4D9G.BoxB` (importing only `K4D9P.Check`, **zero Mathlib**):

```lean
-- In K4D9G.BoxB (Core Lean only; zero Mathlib)
def S4 : List (List Nat) := [...] -- 24 permutations of {0,1,2,3}
def autPerm (F : List (Nat × Nat)) (s : List Nat) : Bool :=
  (List.range 4).all (fun x => decide (s.getD x 0 < 4)) &&
  (List.range 4).all (fun x => (List.range 4).all fun y => decide (s.getD x 0 = s.getD y 0 → x = y)) &&
  (List.range 4).all (fun x => (List.range 4).all fun y => isF F x y == isF F (s.getD x 0) (s.getD y 0))

def permVec (m s : List Nat) : List Nat :=
  [m.getD (s.getD 0 0) 0, m.getD (s.getD 1 0) 0, m.getD (s.getD 2 0) 0, m.getD (s.getD 3 0) 0]

def classOrbOK (F : List (Nat × Nat)) (need : Nat) (orbs : List (List Nat)) : Bool :=
  let auts := S4.filter (autPerm F)
  (boxVecs (capU F 0) (capU F 1) (capU F 2) (capU F 3) need).all fun m =>
    closesU F m || auts.any fun s => orbs.contains (permVec m s)
```

Then `K4D9G.BoxExt` (Mathlib, importing `K4D9P.Box` + `K4D9G.BoxB`) proves ONE uniform combinator:

```lean
theorem job_orb {need : Nat} (H : HypJ G C uu e q cq F need) (v0 : V)
    {orbs : List (List Nat)} (hc : classOrbOK F need orbs = true)
    (hO : ∀ m' ∈ orbs, ∀ uu' : Nat → V, ¬ Hyp G C uu' e q cq F m') : False
```

Proof of `job_orb`:
1. `dom_box` + `H.ncap` + `H.big` yield `m ∈ boxVecs ... need` and `HH : Hyp G C uu e q cq F m`.
2. From `hc`, either `closesU F m = true` (closed by `closesU_sound HH.toU v0`), or `∃ s ∈ S4, autPerm F s = true ∧ permVec m s ∈ orbs`.
3. Extract `hσ`, `hinj`, `hF` from `autPerm F s = true`; clearly `∀ x < 4, (permVec m s).getD x 0 ≤ m.getD (s.getD x 0) 0` (by 4-way case split on `x`).
4. Apply `HH' := HH.relabelU (fun x => s.getD x 0) hσ hinj hF (permVec m s) hm`, and discharge with `hO (permVec m s) hmem (fun x => uu (s.getD x 0)) HH'`.

**Why `job_orb` is strictly better than `K4D9P.Box.job_bad`:**
- **Handles both CertX and R6 uniformly:** Every CertX vector passes `fun _ => not_hyp_of_closed K4D9P.V.<Q>.<tag>.Comb<k>.closed` (polymorphic in `uu'`); vector 142 (`10|C7_10_289|12|6,8,8,8`) passes `fun _ => K4D9P.K25.Final.not_hyp` (`K25/Final.lean:12-13` is already universally quantified over `{uu e : Nat → V}`!).
- **Handles `noQ_close` identically:** `noQ_close H hc := job_orb H (uu 0) hc (fun _ hm => absurd hm List.not_mem_nil)`.
- **Zero per-job `R ⊆ bad` or per-vector `σ` boilerplate:** Each job `(Q, F)` at `(E, r)` simply imports `Cls<c>` privately and chains the `|O_E_r|` (`1..70`) refutations with `List.forall_mem_cons.2`.
- **Single heaviest job (`16|C7_16_813|15`, 70 orbits):** `70 ≤ 90` already fits in one `Jobs` module (`J_big` with 1 job and 70 private `V` imports), or can be split cleanly into two 35-orbit helper lemmas (`List.forall_mem_append.2`) across two modules `J_813_15_a`, `J_813_15_b` if we want a strict `≤ 60` import cap everywhere.
- **Exact verification against `vectors43.json`:** The 1,389 nonempty non-QH jobs across `E = 10..16` require exactly the **4,888** canonical orbit vectors in `vectors43.json` (covering 10,235 raw residual vectors, 2.09× compression): 4,887 indexed in `gen/b1_index_*.json` (4,885 `.Comb0` + 2 `.Comb1`: `13|D53_13_20_1|18|3,9,9,9` and `16|C7_16_813|17|5,8,5,8`) plus vector 142 (`10|C7_10_289|12|6,8,8,8` → `K4D9P.K25.Final.not_hyp`).

---

## (4) QTree and Q-Classification at Δ = 9 (`7v`, `5+2`, `6v`, `5+3`)

### 4.1 7-Vertex Graphs + `5+2` (`E = 10..17`): `K4D9G.QT` + `K4D9G.Core` + `K4D9G.Cell.Iso7*`

Because `comp_shape9` folds `5+2` (`|c0| = 5, |c1| = 2, E ∈ {10, 11}`) into the `(Wset C U).card = 7` branch alongside connected 7-vertex graphs, **one unified 7-vertex `QTree` classifies both `C7` and `D52`**! (The branching order `ord = 1`, identical to `K4D10G.QTree.prs`, was benchmarked against `ord = 0, 2, 3` on `E = 10, 13` and is strictly optimal: `51,495` vs `54,015 / 62,763 / 56,408` leaves at `E = 10`, and `24,464` vs `35,554 / 40,322 / 37,227` at `E = 13`.)

Exact `q43tree` simulation (`MREQ9 = {10:8, 11:7, 12:7, 13:6, 14:6, 15:6, 16:6, 17:5}`, `LMAX = 100` leaves/module):

| `E` | `MREQ` | Tree Nodes | Total Leaves | `cnt` | `deg` | `qh` | `surv` (`iso` / `C7` / `D52`) | `BAD_Q` Reps Hit | Per-`E` Cores (`maxA`) | `M`-mods | `S`-mods (`≤60 M/S`) | `Iso7` mods (`≤50/blk`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 8 | 98,814 | 51,495 | 7,527 | 37,669 | 5,284 | 1,015 (79 / 935 / 1) | 94 / 94 (93+1) | 616 (5) | 730 | 13 | 22 |
| 11 | 7 | 86,535 | 44,085 | 5,720 | 32,006 | 5,797 | 562 (43 / 518 / 1) | 72 / 72 (71+1) | 532 (5) | 613 | 11 | 13 |
| 12 | 7 | 67,942 | 34,161 | 4,789 | 23,991 | 5,097 | 284 (25 / 259 / 0) | 44 / 44 | 381 (5) | 476 | 8 | 7 |
| 13 | 6 | 48,857 | 24,464 | 4,002 | 16,489 | 3,875 | 98 (4 / 94 / 0) | 20 / 20 | 297 (5) | 338 | 6 | 3 |
| 14 | 6 | 32,649 | 16,332 | 2,996 | 10,708 | 2,604 | 24 (1 / 23 / 0) | 8 / 8 | 216 (5) | 228 | 4 | 1 |
| 15 | 6 | 19,676 | 9,840 | 2,251 | 6,137 | 1,444 | 8 (1 / 7 / 0) | 3 / 3 | 110 (5) | 136 | 3 | 1 |
| 16 | 6 | 10,503 | 5,252 | 1,530 | 3,071 | 650 | 1 (0 / 1 / 0) | 1 / 1 | 52 (5) | 75 | 2 | 1 |
| 17 | 5 | 4,801 | 2,401 | 818 | 1,325 | 258 | 0 (0 / 0 / 0) | 0 / 0 | 22 (4) | 33 | 0 | 0 |
| **Sum** | | **369,777** | **188,030** | **29,633** | **131,396** | **25,009** | **1,992 (153 / 1,837 / 2)** | **242 / 242** | **638 distinct** | **2,629** | **47** | **48** |

**Exact coverage checks (verified computationally):**
- Every single one of the 1,839 non-isolated survivors across `E = 10..17` is isomorphic to one of the 242 `q = 7` `BAD_Q` graphs (`240 C7 + 2 D52`), with **0 unmapped survivors**, **0 other disconnected non-isolated graphs** (since `4 + 3` has `≤ 9` edges), and **0 missing `BAD_Q` representatives**.
- Notice `E = 13..17` trees are **node-for-node identical** to `K4D10G.QT.E13..17` (because all QH cores at `E = 13..17` already have `A ≤ 5` / `A ≤ 4` at `E = 17`). We emit them fresh under `K4D9G.QT.E10..17` using `K4D9P.QTree` (zero dependency on `K4D10G`).

**Five-Canonical-Core Compression (`K4D9G.Core.*`):**
All 2,226 per-`E` minimal QH cores across `E = 10..17` deduplicate to **638** distinct 21-bit masks, which partition into **only 5 isomorphism classes**:

| `repId` | `|E|` | Degree Sequence | `A` | `|pw|` | `|Lf|` | Labelled Cores Covered | Representative 21-bit Mask (`prs`) |
|---:|---:|---|---:|---:|---:|---:|---:|
| 0 | 7 | `[2,2,2,2,2,2,2]` (`C_7`) | 3 | 21 | 29 | 296 | `44336` |
| 1 | 8 | `[3,3,2,2,2,2,2]` | 5 | 12 | 56 | 196 | `48177` |
| 2 | 9 | `[4,3,3,2,2,2,2]` | 5 | 18 | 38 | 88 | `48752` |
| 3 | 10 | `[4,4,3,3,2,2,2]` | 4 | 24 | 32 | 56 | `49058` |
| 4 | 10 | `[4,4,3,3,2,2,2]` | 4 | 20 | 32 | 2 | `63378` |
| **Total** | | | **≤ 5** | | | **638** | (All 22 cores of `E = 17` lie in `{0, 3, 4}`, `A ≤ 4`) |

- `K4D9G.Core.Data` (Core Lean) defines global `cores5 : List Nat` (length 638, indexed by `QT.E10..E16`) and `cores4 : List Nat` (length 22, indexed by `QT.E17`), plus `coreRepMasks : List Nat := [44336, 48177, 48752, 49058, 63378]`.
- `K4D9G.Core.QH` (1 Mathlib module via `K4D9P.QHSplit`, chunks of 8) proves the **5** certificates `qhRep0..qhRep4 : qhCert 7 (cqOf rep_i) pw_i lf_i A_i = true` (with `A_i = 3, 5, 5, 4, 4`).
- `K4D9G.Core.Map0..Map10` (11 Core-Lean modules, ≤ 60 masks each) verify `isoMask c rep τ = true` by `decide +kernel` for all 638 masks (`adjQ (cqOf rep) a b == adjQ (cqOf c) (τ a) (τ b)` and bijection check on `< 7`).
- `K4D9G.Core.All5` and `K4D9G.Core.All4` (2 Mathlib modules, privately importing `Map*` and `QH`) prove:
  ```lean
  theorem core5_close {qm c : Nat} (hc : c < cores5.length) (hsub : (cores5.getD c 0 &&& qm) = cores5.getD c 0)
      (H : HypJ G C uu e 7 (cqOf qm) F need) (hneed : 21 ≤ need) : False
  theorem core4_close {qm c : Nat} (hc : c < cores4.length) (hsub : (cores4.getD c 0 &&& qm) = cores4.getD c 0)
      (H : HypJ G C uu e 7 (cqOf qm) F need) (hneed : 20 ≤ need) : False
  ```
  using `H.restrict` → `H1.relabel τ` → `job_qh_sum` (`4 * A ≤ 20 < 21` for `cores5`; `4 * A ≤ 16 < 20` for `cores4`).

**Factored Per-`E` Q-Classification (`K4D9G.Cell.Iso7E<E>*`):**
Instead of repeating survivor isomorphisms inside each `E<E>F<r>.lean` (as in `K4D10G/qlist/tree/gen_cell7.py`), we prove **once per `E ∈ 10..16`** (independent of `F` and `need`!):
```lean
theorem classify7_E {cq : List (Nat × Nat)} {F : List (Nat × Nat)} {need : Nat}
    (H : HypJ G C uu e 7 cq F need) (hneed : 21 ≤ need)
    (hE : popc 21 (qmOf C e) = E) (hiso : ∀ a < 7, ∃ b < 7, C.Adj (e a) (e b))
    (hrep : ∀ idx < reps7_E.length, ∀ e' : Nat → X, HypJ G C uu e' 7 (reps7_E.getD idx []) F need → False) :
    False
```
Internally, `Iso7E<E>B<k>` (**Core-Lean-only** witness blocks importing only `K4D9P.QDefs` + `QT.E<E>.Data`, ≤ 50 survivors per block; 21 blocks for `E10`, 12 for `E11`, 6 for `E12`, 2 for `E13`, plus inlined witnesses for `E14..16` — **41 Core + 7 Mathlib = 48 modules total**) proves `isoBlockOK slice_k reps7_E wit_k = true` by `decide +kernel` (checking either isolated vertex `a < 7` with `∀ b < 7, adjQ (cqOf m) a b = false`, or valid bijection `τ` with `adjQ (reps7_E[idx]) a b == adjQ (cqOf m) (τ a) (τ b)`). Then `Iso7E<E>.All` (1 tiny Mathlib wrapper per `E = 10..16`, privately importing `QT.E<E>.Root`, `Core.All5`, and its `≤ 21` `B`-blocks) invokes one generic lemma `classify7_of_wit` (using `sorted_setup`, `core5_close`, `iso_contra`, and `H.relabel`). Each active `E<E>F<r>` then simply supplies `hrep` over the `≤ 94` distinct `Q` reps (importing at most **5** `Jobs.J*` modules!).

### 4.2 6-Vertex Graphs (`E = 10..15`): Degree-Sorted `K4D9G.Q6Tree` / `QT6` + `Iso6`

At Δ = 9, raw 15-bit enumeration (`K4D9P.Q6.go6`) has `4,944` masks (`3,003` at `E = 10`), violating memory budgets. Adding degree sorting (`sortedM6 qm : ∀ i < j < 6, degM6 qm j ≤ degM6 qm i`) reduces `4,944 → 153` masks (matching `PLAN_K4D9_ERRATA.md` E5 exactly):

| `E` | Raw `C(15, E)` | Degree-Sorted `surv` | Isolated (`K5+K1`) | `BAD_Q` (`C6`) Reps | `QT6` Leaves (`cnt` / `deg` / `surv`) | `QT6` `M`-mods (`LMAX=100`) | `Iso6` mods |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 3,003 | 79 | **1** | 14 / 14 | 1,709 (432 / 1,198 / 79) | 24 | 3 |
| 11 | 1,365 | 43 | 0 | 9 / 9 | 1,006 (277 / 686 / 43) | 14 | 1 |
| 12 | 455 | 25 | 0 | 5 / 5 | 502 (134 / 343 / 25) | 7 | 1 |
| 13 | 105 | 4 | 0 | 2 / 2 | 194 (72 / 118 / 4) | 3 | 1 |
| 14 | 15 | 1 | 0 | 1 / 1 | 52 (26 / 25 / 1) | 1 | 1 |
| 15 | 1 | 1 | 0 | 1 / 1 | 16 (5 / 10 / 1) | 1 | 1 |
| **Sum** | **4,944** | **153** | **1** | **32 / 32** | **3,479** | **50** | **8** |

- `K4D9G.Q6Tree` (**Core Lean only**, importing `K4D9P.QTree`): defines `pr6 p := pr (p + 6)`, `incid6`, `degM6`, `sortedM6`, `QT6` (`.node | .cnt | .deg i j | .surv` — no `.core`), `chkQ6`, `PQ6`, `qt6_sound`, `PQ6_of_chk`, `PQ6_node`.
- `K4D9G.Q6Glue` (Mathlib, importing `K4D9P.Q6` + `K4D9G.Q6Tree`): proves `exists_sorted6`, `sorted6_setup`, and **`iso_contra6`** (refuting the 1 isolated mask `K5 + K1` at `E = 10` using `hiso : ∀ a < 6, ∃ b < 6, C.Adj (e a) (e b)`).
- `K4D9G.QT6.E10..E15.{Data, M*, Root}`: 62 Core-Lean modules (max 24 `M`-imports in `QT6.E10.Root`, so 1-level `Root` is already well below the 60-import cap).
- `K4D9G.Cell.Iso6E10..E15*`: 8 factored classification modules (`153` sorted masks → `32` `C6` reps, 0 unmapped).

### 4.3 Disconnected `5+3` Graphs (`E = 10..13`): `K4D9G.Q53` + `Iso53`

From `comp_shape9`, the `t = 2 + 1` case with `|c0| = 5, |c1| = 3` gives disjoint sets `A, B` (`|A| = 5, |B| = 3`), disjoint from `U`, no `C`-edges between `A` and `B`, every `U`-avoiding `C`-edge inside `A` or `B`, and no isolated vertices in `B` (`∀ b < 3, ∃ b' < 3, C.Adj (eB b) (eB b')`, which forces `2 ≤ e(B) ≤ 3`, so `7 ≤ e(A) = E - e(B) ≤ 10`).

Sorting degrees **independently** on `A` (5v, `pr5 p := pr (p + 11)`, 10 pairs, `2^10 = 1024` masks) and `B` (3v, `pr3 p := pr (p + 18)`, 3 pairs, `2^3 = 8` masks):
- `5v` degree-sorted masks: `e5 = 7` (10 masks), `e5 = 8` (4), `e5 = 9` (1), `e5 = 10` (1) — **16 masks total**.
- `3v` degree-sorted masks: `e3 = 2` (1 mask: `P3`), `e3 = 3` (1 mask: `K3`) — **2 masks total**.
- Component-sorted `(m5, m3)` pairs: `E = 10` (14 pairs → 6 reps), `E = 11` (5 → 3 reps), `E = 12` (2 → 2 reps), `E = 13` (1 → 1 rep `K5+K3`) — **22 pairs total covering all 12 `D53` reps (0 unmapped)!**
- **Certificate:** A single Core-Lean `decide +kernel` scan over `List.range 1024` (5v) and `List.range 8` (3v) in `K4D9G.Q53B` proves `∀ m5 < 1024, sortedM5 m5 → popc 10 m5 = e5 → m5 ∈ L5 e5` and `∀ m3 < 8, sortedM3 m3 → popc 3 m3 = e3 → m3 ∈ L3 e3` in milliseconds (no tree needed!). `K4D9G.Q53` (Mathlib) adds `exists_sorted5`, `exists_sorted3`, `combine53` (building `e : Nat → V` on `0..7` with `cq53Of m5 m3`), and `K4D9G.Cell.Iso53` maps all 22 pairs to the 12 `D53` reps in **1 module**.

---

## (5) Module Plan (`K4D9G.*`), Build Order, Memory Risks, and Generators

### 5.1 Complete Module Plan & Build Order

Every layer below sits on top of the already-built/building `K4D9P.*` foundation (`Check, World, Sound, CertX, R6, Box, UCyc, QH, QHSplit, QTree, QDefs, QGlue, Q6, V/*, K25/Final`) and `K4D9F.Frame`/`MainC`. Private `import` firewalls (`import M` instead of `public import M`) are placed at **every** boxed boundary so no module's transitive public closure ever exceeds ~300 modules (well below `BUILD_PLAN_K4D9.md:63`'s 400 cap).

| Stage | Modules (`K4D9G.*`) | Core / Mathlib | Count | Public vs Private Imports | Max Leaves / Imports | Est. Peak VmHWM |
|---|---|---|---:|---|---|---:|
| **S1** | `K4D9G.BoxB`, `K4D9G.Q6Tree`, `K4D9G.Q53B`, `K4D9G.Cell43.Pat` | Core Lean | 4 | `public import K4D9P.{Check,QTree}` | – / ≤ 2 | ~200 MiB |
| **S2** | `K4D9G.BoxExt`, `K4D9G.Q6Glue`, `K4D9G.Q53` | Mathlib | 3 | `public import K4D9P.{Box,QGlue,Q6}` + S1 | – / ≤ 4 | ~450 MiB |
| **S3** | `K4D9G.Core.Data`, `Map0..10` (Core); `QH`, `All5`, `All4` (Mathlib) | 12 Core + 3 Mathlib | 15 | `All5`/`All4` **privately** import `Map*`, `QH`; `public import K4D9G.{BoxExt,Core.Data}` | ≤ 60 maps / ≤ 13 imp | ~480 MiB |
| **S4** | `K4D9G.QT.E10..E17.{Data,M*,S*,Root}` | **100% Core** | 2,692 | `M*`: `public Data`; `S*`: `public Data` + **private** `≤ 60 M*`; `Root`: `public Data` + **private** `≤ 33 S*/M*` | ≤ 100 lv / ≤ 60 imp | ~320 MiB |
| **S5** | `K4D9G.QT6.E10..E15.{Data,M*,Root}` | **100% Core** | 62 | `M*`: `public Data`; `Root`: `public Data` + **private** `≤ 24 M*` | ≤ 100 lv / ≤ 24 imp | ~260 MiB |
| **S6** | `K4D9G.Cell.Cls0..Cls21` (`E = 7..16`, 110 classes) | **100% Core** (`BoxB`) | ~22 | `public import K4D9G.BoxB` only! (≤ 11 empty or ≤ 4 nonempty classes/mod; heaviest `work ≤ 17,520`) | ≤ 220 box / 1 imp | ~280 MiB |
| **S7** | `K4D9G.Jobs.J0..J91` (1,389 bad jobs, sorted by `(shape,E,r,Q)`) | Mathlib | 92 | `public import K4D9G.BoxExt`; **private** `import K4D9P.V.*`, `K4D9P.K25.Final`, `K4D9G.Cell.Cls*` | ≤ 40 jobs / ≤ 60 V-imp* | ~650 MiB |
| **S8** | `K4D9G.Cell.{Iso7E10..16*, Iso6E10..15*, Iso53}` | 43 Core + 14 Mathlib | 57 | `B`-blocks: Core (`K4D9P.QDefs`/`Q6Tree` + `Data`); `All`: **private** `import QT.Root, Core.All5, B*` | ≤ 50 surv / ≤ 23 imp | ~480 MiB |
| **S9** | `K4D9G.Cell.{E*F* (57), Q6E*F* (46), Q53E*F* (24)}` | Mathlib | 127 | `public import K4D9P.QGlue/Q6/Q53`; **private** `import Iso*, Jobs.J*` (≤ 5 `J`-mods each!) | ≤ 94 arms (2 helpers if >50) / ≤ 6 imp | ~500 MiB |
| **S10** | `K4D9G.Cell43.{Comp,Setup,Count,K7,CloseLow,Close7E10..17,Close7,Close6,Close8,MainCore,Main,Axioms43}` + `K4D9F.C43` | Mathlib | 20 | `Close*` **privately** import `Cell.*`; `K4D9F.C43` **privately** imports `Cell43.Main` | ≤ 33 arms / ≤ 12 imp | ~580 MiB |
| **Total** | **Entire B1 Link** | **2,835 Core + 259 Mathlib** | **3,094** | Every firewall module breaks transitive `.olean` loading | **All ≤ 100 lv, ≤ 60–70 imp** | **All ≤ 700 MiB** |

*\*Note on Stage S7:* Job `16|C7_16_813|15` has 70 orbit vectors (`≤ 90` cap). Either emit it alone in 1 module with 70 private `V` imports (measured safe: Gate 0C `Comb` modules handled up to 90 imports well under cap), or split into `J_813_15_a` (35 orbits) + `J_813_15_b` (35 orbits) + `J_813_15` (`List.forall_mem_append.2`), keeping **every** module strictly `≤ 60` imports (+2 modules, 94 total).

**Build order:** Strictly `S1 → S2 → (S3, S4, S5, S6 in any order) → S8` and `S7` (which requires `K4D9P.V.*` and `K4D9P.K25.Final`) `→ S9 → S10`. Notice that **Stages S1–S6 and S8 (2,855 modules) do NOT depend on `K4D9P.V.*`** and can be generated and built **immediately in parallel** while `buildB1_list.txt` (the 20,427 `V` modules) finishes! Only `S7 → S9 → S10` (239 modules) wait on `K4D9P.V.*`.

### 5.2 Memory Risk Analysis & Mitigations (≤ 1000 MiB Hard Cap)

1. **`QT.E10..E15.Root` flat-import OOM (HIGH RISK if unmitigated):**
   - `QT.E10` has 730 `M`-modules (vs 338 in K4D10G `E13`). Importing 730 modules into `Root` would exceed 1000 MiB.
   - **Mitigation:** Two-level `S`-layer (`cutS` on the DFS-ordered binary skeleton `sk`, grouping contiguous `M`-module ranges up to `≤ 55` private `M`-imports per `S<j>`, giving `≤ 13` `S`-modules in `Root`). Because `S<j>` imports `M*` privately, `Root` loads only `Data` + `13` tiny `S`-headers (~200–300 MiB).
2. **`Jobs.J<k>` V-import OOM (HIGH RISK if unmitigated):**
   - Naive `BJ = 40` jobs/module (K4D10G `gen_jobs.py:132`) would import >300 `V.*` modules into one `J<k>` and OOM; furthermore, `public import` would leak all 4,887 `V` modules into `Cell` and `Cell43`.
   - **Mitigation:** Pack `J<k>` by cumulative V-import count `≤ 60` (splitting the single 70-orbit job `16|C7_16_813|15` into 35+35 if desired), sort jobs by `(shape, E, r, Q)` so each `Cell.E*F*` touches `≤ 5` `J`-modules, and use **private `import`** for all `K4D9P.V.*`, `K4D9P.K25.Final`, and `K4D9G.Cell.Cls*`!
   - Also check `K4D9P.V.*.Comb*` public closure: each `Comb` currently `public import`s its `Part*` and `Ctx` (which `public import`s `PtR*`), all Core Lean (~5–90 small Core `.olean`s). Importing 60 `Comb`s privately loads ~60 Core contexts + 1 Mathlib (`K4D9G.BoxExt`), estimated 550–700 MiB — **pilot the heaviest `J` module (`16|C7_16_813|15` and a 60-import `J` module) first** before running all 92!
3. **`Cell.E10F4` / `E10F5` 1,015-arm survivor OOM (HIGH RISK if unmitigated):**
   - Eliminated by factoring `Iso7E10` into 21 blocks of `≤ 50` survivors (`≤ 50` `decide +kernel` isomorphism checks per module, privately imported by `Iso7E10.All`), reducing `E10F4` / `E10F5` to 94 distinct `Q` reps (split into two 47-arm helper theorems inside `E10F4` / `E10F5` to keep elaborator recursion shallow).
4. **`Cell.Cls*` `classOrbOK` kernel memory (MEDIUM RISK):**
   - Moving `classOrbOK` to Core-Lean `K4D9G.BoxB` (no Mathlib) drops base memory from ~450 MiB to ~180 MiB. Skipping `E = 17` (via `job_qh_sum`) drops max `work` from `39,180` to `17,520` (`E = 16, r = 7`: `|B| = 120, |Aut| = 2, |O| = 70`). Packing by cumulative `work ≤ 25,000` (1–4 nonempty classes per module) keeps every `Cls` module under ~300 MiB.
5. **`Core.QH` `qhPairs` kernel memory (LOW RISK):**
   - Only 5 canonical cores (`max |Lf| = 56`, `max |pw| = 24` for `coreRep 1`), chunked with `CH = 8` via `K4D9P.QHSplit` (7 small `qhPairs` calls for `coreRep 1`, well below K4D10G's measured safe `CH = 8` on 6 cores/module).
6. **Final assembly (`Cell43.Main` & `K4D9F.C43`) transitive closure (LOW RISK with firewalls):**
   - Because `CloseLow`, `Close7E10..17`, `Close6`, `Close8` privately import `Cell.*`, and `K4D9F.C43` privately imports `Cell43.Main`, `K4D9F.Main` sees only `K4D9F.MainC` + 1 theorem `openCell9_43`, keeping memory flat (~500–600 MiB). Verify with `#audit_axioms K4D9G K4D9F` (`K4D9B.AxL.Cmd`, confirming axioms `⊆ {propext, Classical.choice, Quot.sound}`).

### 5.3 Generator Scripts to Write (`k4d9/lean_probe/genb1/`)

All generators are deterministic Python 3 (plus an optional C port `q43tree9.c` for speed, though pure Python already generates all 8 trees `E = 10..17` in ~25 s total!). Every generator verifies its Python mirror of the Lean checker before emitting `.lean` files and writes its exact topological module list.

| # | Script (`k4d9/lean_probe/genb1/`) | Inputs | Outputs |
|---|---|---|---|
| 1 | `gen_qtree9.py` | `E ∈ 10..17`, `MREQ9 = {10:8,11:7,12:7,13:6,14:6,15:6,16:6,17:5}`, `LMAX = 100`, `SMAX = 55` | `data/qtree9_E{10..17}.json`, `data/cores9.json` (638 distinct cores + 5 canonical reps + `τ`), `src/K4D9G/Core/{Data,QH,Map0..10,All5,All4}.lean`, `src/K4D9G/QT/E{10..17}/{Data,M*,S*,Root}.lean`, `lists/b1_qt7.txt` |
| 2 | `gen_qtree6.py` | `E ∈ 10..15`, `LMAX = 100` | `data/qtree6_E{10..15}.json` (153 sorted masks), `src/K4D9G/QT6/E{10..15}/{Data,M*,Root}.lean`, `lists/b1_qt6.txt` |
| 3 | `gen_cls9.py` | `REPS` (11 atlas 4v graphs), `E ∈ 7..16`, `D = 9` | `data/classes9.json` (orbits `O_E_r`, `need`, `work` for all 110 classes), `src/K4D9G/Cell/Cls{0..21}.lean`, `lists/b1_cls.txt` |
| 4 | `gen_jobs9.py` | `gen/vectors43.json`, `gen/b1_index_*.json`, `data/classes9.json`, `VMAX = 60`, `JMAX = 40` | `data/jobs9.json` (1,389 jobs → `J<k>.job<i>` mapping, incl. vector 142 → `K4D9P.K25.Final.not_hyp` and exact `.Comb0`/`.Comb1` paths), `src/K4D9G/Jobs/J*.lean`, `lists/b1_jobs.txt` |
| 5 | `gen_cell_iso9.py` | `data/qtree9_E{10..16}.json`, `data/qtree6_E{10..15}.json`, `gen/vectors43.json`, `BMAX = 50` | `data/iso9.json` (ordered `reps7_E`, `reps6_E`, `reps53_E` and verified permutations `τ`), `src/K4D9G/Cell/{Iso7E10..16*,Iso6E10..15*,Iso53}.lean`, `lists/b1_iso.txt` |
| 6 | `gen_cell_glue9.py` | `data/classes9.json`, `data/jobs9.json`, `data/iso9.json` | `src/K4D9G/Cell/{E*F*,Q6E*F*,Q53E*F*}.lean` (127 active glue modules), `src/K4D9G/Cell43/{CloseLow,Close7E10..17,Close7,Close6,Close8}.lean`, `lists/b1_cell.txt` |
| 7 | `b1_link_order.py` | `src/K4D9G/**/*.lean`, `src/K4D9F/C43.lean` (dependency DAG scan, port of `k4d10/gen43cert/bridge_order.py`) | `buildB1_link_pre.txt` (S1–S6, S8: buildable before `V` finishes) and `buildB1_link_post.txt` (S7, S9, S10 + `Axioms43` + `K4D9F.C43`) |

Hand-written Lean files (**15 small files** total): `K4D9G.{BoxB,BoxExt,Q6Tree,Q6Glue,Q53B,Q53}` (6), `K4D9G.Cell43.{Pat,Comp,Setup,Count,K7,MainCore,Main,Axioms43}` (8), and `K4D9F.C43` (1).

---

## (6) Audit of Mathematical / Port Issues at Δ = 9 (`BLOCKING` / `MAJOR` / `MINOR`)

No mathematical errors were found in the Δ = 9 (4,3) proof itself (all filters are sound and exact, all 286 non-QH Q-graphs and 4,888 orbit vectors are accounted for, `E ≤ 9` and `E = 17` and `E ≥ 18` all close). However, **four hard port-blockers** would break a direct copy of `K4D10G` or the verbatim-ported `K4D9P/{Box,Q6}` files if not fixed as designed above:

### BLOCKING (must be implemented as designed in §§1–5; none are mathematical obstructions)

- **BLOCKING-1 (`k4d10/lean/src/K4D10G/Cell43/Comp.lean:123-255` & `MainCore.lean:68-72`):**
  1. `comp_shape` hardcodes `hE : 13 ≤ E` and forces the `t = 2 + 1` branch to be complete `K5 + K3` (`E = 13`). At Δ = 9 (`hE : 10 ≤ E`), `t = 2 + 1` admits both `5 + 2` (`E ∈ {10, 11}`, 2 graphs, `|Wset| = 7`) and non-complete `5 + 3` (`E ∈ 10..13`, 12 graphs, `|Wset| = 8`).
  2. **Sub-bug at `MainCore.lean:68-72`:** `hW6 : 6 ≤ (Wset C U).card` is proved from `13 ≤ E ≤ C(|Wset|, 2)` and `C(5, 2) = 10 < 13`. At `E = 10`, **`10 ≤ C(5, 2)` does NOT rule out `|Wset| = 5`**! `comp_shape9` MUST prove `6 ≤ (Wset C U).card` directly from connectivity of `c0` (`cset c0 ⊆ Wset C U` when `c0.supp.ncard ≥ 2`), as specified in §1.1 item 4.
- **BLOCKING-2 (`k4d9/lean_probe/src/K4D9P/Q6.lean:75-138` & `k4d10/lean/src/K4D10G/Cell43/Close6.lean:31-33`, `MainCore.lean:32-35,80-89`):**
  1. The newly-ported `K4D9P/Q6.lean` retains unsorted `go6`, which enumerates `4,944` masks (`3,003` at `E = 10`), causing OOM and missing erratum E5 (`4,944 → 153` via `K4D9G.Q6Tree` / `Q6Glue`).
  2. **Missing `hiso` on 6v at `E = 10`:** Unlike Δ = 10 (`E ≥ 13 > C(5, 2)`), at `E = 10` the 6-vertex mask `K5 + K1` (degree sequence `(4,4,4,4,4,0)`) has 10 edges, nonincreasing degrees, and an **isolated vertex**, so it is NOT in `Qs43` (`CONN[6]`). `Close6` and `MainCore`'s `C6` signature MUST add `hiso : ∀ a < 6, ∃ b < 6, C.Adj (e a) (e b)` (from `hiso_of ... 6`) and close `K5 + K1` with `iso_contra6` (§4.2).
- **BLOCKING-3 (`k4d9/lean_probe/src/K4D9P/Box.lean:71-100`):**
  The newly-ported `K4D9P/Box.lean` lacks both (a) `Aut(F)` orbit transport (`Hyp.relabelU` + `classOrbOK` / `job_orb`, required because `K4D9P.V.*` certifies only the 4,888 canonical orbit representatives, not all 10,235 raw residual vectors) and (b) support for R6 refutations (`job_bad` requires `check43 q cq F m = false`, which fails on vector 142 `10|C7_10_289|12|6,8,8,8` proved via `K4D9P.K25.Final.not_hyp : ¬ Hyp ...`). Resolved by `K4D9G.BoxB` + `K4D9G.BoxExt.job_orb` (§3.2).
- **BLOCKING-4 (`k4d9/exp01/sweep43_r6.py:363` & `k4d9/lean_probe/gen/vectors43.py:14`):**
  Both scripts loop `for e in range(10, 17):`, omitting `e = 17` entirely. While `e = 17` indeed produces 0 open vectors (all 10 connected 7v graphs have `A ≤ 2 < 5 = Mreq(17)` and `pok = False`), the Lean proof MUST still emit `QT.E17` + `Core.All4` + `Close7E17` (§2.3, §4.1) to close the gap between `E = 16` and `K7C` (`E ≥ 18`).

### MAJOR

- **MAJOR-1 (Flat import / duplication OOMs in `k4d10/qlist/tree/{emit_qtree.py:75,gen_cell7.py:87-155}` and `k4d10/gen43cert/gen_jobs.py:132-139`):**
  Porting K4D10G's flat `QT.Root` (`730` imports at `E = 10`), per-`E` unfactored `Cell.E*F*` (`1,015` survivors × multiple `F`), per-`E` `qhCert` cores (`2,226` proofs), and `BJ = 40` public-import `Jobs.J*` (`>300` `V` imports) would exceed the 1000 MiB VmHWM cap. Mitigated completely by two-level `QT.E*.S*` + private imports, 5-canonical-core `K4D9G.Core`, factored `Cell.Iso7*`/`Iso6*`/`Iso53`, and V-budgeted (`≤ 60`) private-import `Jobs.J*` (§§4–5).
- **MAJOR-2 (`k4d9/lean_probe/gen/emitB1.py:155,166-172`):**
  1. Two vectors end in `.Comb1` rather than `.Comb0` (`13|D53_13_20_1|18|3,9,9,9` and `16|C7_16_813|17|5,8,5,8`); `gen_jobs9.py` MUST resolve closing module names from `gen/b1_index_*.json`.
  2. `emitB1.py:166-172` leaves an empty directory `src/K4D9P/V/C7_10_289/G12_6888/` for R6-deferred vector 142; `gen_jobs9.py` MUST bind `10|C7_10_289|12|6,8,8,8` explicitly to `K4D9P.K25.Final.not_hyp`.
- **MAJOR-3 (`k4d9/lean_probe/src/K4D9P/Box.lean:3-5` & `Q6.lean:3`):**
  Because `K4D9P.Box` and `K4D9P.Q6` import Mathlib, putting `classOrbOK` (`K4D9G.BoxB`) and `QT6` (`K4D9G.Q6Tree`) into separate **Core-Lean-only** modules keeps all ~2,840 `QT`, `QT6`, `Cls`, and `Core.Map` modules Mathlib-free (~150–320 MiB).

### MINOR

- **MINOR-1 (`k4d10/lean/src/K4D10G/Cell43/K7.lean:28-98` vs `k4d9/lean_probe/src/K4D9F/Frame.lean:19-80`):**
  `K4D9F.k7c_dense9` already proves Lemma K7C at `Δ = 9`; `K4D9G.Cell43.K7.k7c_cell9` should simply delegate to `K4D9F.k7c_dense9` instead of duplicating the 70-line `Miss3`/`hτ` proof.
- **MINOR-2 (`k4d9/lean_probe/src/K4D9P/K25/Final.lean:12-13`):**
  Verify `K4D9P.WF.wfK25` alongside the 4,887 per-`Comb` `wf` theorems (already checked in `K4D9P/WF.lean:27`; not needed for soundness since `Hyp` is instantiated from a real graph `G`, only for non-vacuity audit L-M1).
- **MINOR-3 (`k4d9/lean_probe/src/K4D9P/V/C7_10_289/G12_6888/`):**
  Empty leftover directory from `emitB1.py` R6 deferral; harmless to Lean/lake, can be ignored or pruned during PR sync.

B1 design: READY (all filters verified exact with 0 mathematical gaps; all 4 K4D10→K4D9 port blockers and memory risks resolved; ~3,094 new K4D9G modules with 91.6% Core Lean ready for generator implementation and build)
