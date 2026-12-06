Neon review of the K4D9 (4,3) link and B5 cells; not a proof; native review pending

# Adversarial Lean Review 3: K4D9 (4,3) Link Glue and B5 Cells `(4,2)`, `(5,0)`, `(5,1)`, `(6,0)` (`k = 4`, `Δ = 9`)

Scope: adversarial mathematical, logical, and generator audit of the Δ = 9 (4,3) link glue (`K4D9P.Cell43.*`, `K4D9P.{Q5,Full5,GoN,Box,Aut}`, `K4D9P.L43.*`, `cell43/gen_link9.py`), B5 cells (`K4D9P.Cell42.*`, `K4D9F.Cell50`, `K4D9V.*` + `w51d9/{s5_9,gen5_9}.py`, `K4D9X.*` + `w60d9/{s6_9,gen6_9}.py`), and top-level cell statements (`K4D9F.{MainC,Frame,C43,Main12,C42,B5}`). All Python spot-checks were run independently under `nice -n 19`, `timeout 600`, `ulimit -v 1500000` without invoking Lean/Lake.

---

## Task (1): `(4,3)` Glue (`cell43_core9`, `Main9`, `Comp9`, `BadQ`, `Glue5`/`6`/`8`, `Aut`)

### 1.1 Exhaustiveness of `cell43_core9`'s `(E, |Wset|)` Case Split

Audited `K4D9P/Cell43/MainCore9.lean:31-180`, `K4D9P/Cell43/Comp9.lean:25-155`, `K4D9P/Cell43/K7.lean:28-98`, `K4D9P/Cell43/Count.lean:38-187`, `K4D9P/Cell43/Setup.lean:22-130`, `K4D9P/Cell43/Main9.lean:38-73`.

- **Contradiction & accounting (`MainCore9.lean:55-74`):** Assumes `42 < C.card` (i.e. `43 ≤ C.card`), sets `E := (C.filter fun e => ∀ v ∈ e, v ∉ U).card`, labels `U` bijectively by `uu : Nat → V` on `{0..3}`, and applies `acct` (`Count.lean:38-101`):
  `C.card ≤ (6 - |F|) + Σ_{x<4} nC uu x + E`, with `|F| ≤ 6` (`Fof6_le`), yielding `37 + |F| - E ≤ Σ nC uu x`. (Under `Nat` subtraction, if `E > 37 + |F|`, RHS `0 ≤ Σ` holds trivially; for `E ≤ 37 + |F|`, `37 + |F| - E` is exact.) `pattern_rep` (`Setup.lean:74-83`, backed by `Pat.lean:45-52` `decide +kernel` over all 64 patterns and `S4`) + `HypJ.relabelU` (`Setup.lean:98-122`) soundlessly maps `(uu, Fof6 (pat G uu))` to `(uu ∘ s, REPS[r])` for some `r < 11` with identical `|F|` and `need = 37 + |REPS[r]| - E`.
- **`E ≤ 9` (`MainCore9.lean:75-76`):** Discharged directly by `K4D9P.L43.CloseLow.closeLow r E hr hlow (RU H0)` covering all `11 × 10 = 110` `(r, E)` pairs via `noQ_close` (`QGlue.lean:295-296`) on `classOK (REPS[r]) (37 + |F| - E) [] = true`.
- **`E ≥ 10` and `|Wset C U| ≤ 7` (`MainCore9.lean:82-125`):**
  - `|Wset| ≤ 4` is ruled out by `avoid_le_choose` (`E ≤ C(4,2) = 6 < 10`).
  - `E ≥ 18` forces `|Wset| = 7` (since `C(6,2) = 15 < 18`) and closes via `k7c_cell` (`K7.lean:28-98`), invoking Δ-parametric `K4D10M.K7.k7c` at `Δ = 9` (`6 ≤ 9`, `|M| = 21 - |S| ≤ 3`, `τ(C[W]) ≥ 3` because `2 * 6 = 12 < 18`), yielding `C.card ≤ 7 * (9 - 3) = 42`.
  - Remaining `10 ≤ E ≤ 17` splits exhaustively into `|Wset| ∈ {5, 6, 7}`:
    - `|Wset| = 5`: `E ≤ C(5,2) = 10` forces `E = 10`, `popc 10 (qm5Of H e) = 10`; dispatched to `C5`.
    - `|Wset| = 6`: `E = popc 15 (qm6Of H e) ≤ 15` forces `10 ≤ E ≤ 15` (so `E > 15` is unreachable); dispatched to `C6` **with** `hiso : ∀ a < 6, ∃ b < 6, H.Adj (e a) (e b)` (from `hiso_of`, valid because `Wset` consists precisely of non-isolated vertices of `H − U`).
    - `|Wset| = 7`: `10 ≤ E ≤ 17`, `E = popc 21 (qmOf H e)`; dispatched to `C7` with `hiso` (`hiso_of`). Note `5 + 2` components (`E ∈ {10, 11}`) satisfy `|Wset| ≤ 7` and land cleanly here (and `QT.E10`/`E11` do not assume connectivity, mapping `5 + 2` survivors to `D52_*`).
- **`E ≥ 10` and `|Wset C U| > 7` (`MainCore9.lean:126-179`, `Comp9.lean:25-155`):**
  - `comp_shape9` splits `T = compHalfSum (H, U) = 3` by max component `t_i = ⌊|c_i|/2⌋`:
    - `∃ c0, t_0 = 3` ⇒ all other components have `t = 0` (`≤ 1` vertex, 0 edges), so `Wset ⊆ cset c0`, hence `|Wset| ≤ 7` (left branch).
    - `∃ c0, t_0 = 2` ⇒ unique `c1 ≠ c0` with `t_1 = 1` and all other components edgeless; `|c0| = 4` gives `E ≤ C(4,2) + C(3,2) = 9 < 10`, forcing `|c0| = 5`. If `|c1| = 2`, `|Wset| ≤ 5 + 2 = 7` (left branch). If `|c1| = 3`, returns disjoint `A = cset c0` (`|A| = 5`), `B = cset c1` (`|B| = 3`) outside `U`, with no `C`-edges between `A` and `B`, and `Wset ⊆ A ∪ B` (right branch).
    - All `t_i ≤ 1` ⇒ `E ≤ 3 * ∑ t_i = 9 < 10`, contradiction.
  - Because `¬ (|Wset| ≤ 7)` holds in this branch, `|Wset| ≥ 8` and `Wset ⊆ A ∪ B` (`|A ∪ B| = 8`) force `Wset = A ∪ B` (`hWAB`, `MainCore9.lean:133`), so `hiso` holds on all 8 labels and there are no `C`-edges between `{0..4}` and `{5..7}` (`hcross`). Hence `pp8` (10 pairs in `{0..4}` + 3 pairs in `{5..7}`, verified by `pp8_lt`/`pp8_inj`/`pp8_cover` in `Glue8.lean:25-50`) covers every `U`-avoiding `C`-edge, giving `E = popc 13 (qm8Of H e) ≤ 13` (so `5 + 3` with `E > 13` is unreachable); dispatched to `C8` for `10 ≤ E ≤ 13`.

### 1.2 Exact Match of `C5`/`C6`/`C7`/`C8` Between `MainCore9` and `Main9`

- `C7` (`10 ≤ E ≤ 17`): `Main9.lean:42-52` splits `E ∈ {10..17}` into `L43.E10..E17.Close7.close7`. Exact match.
- `C6` (`10 ≤ E ≤ 15`): `Main9.lean:53-61` splits `E ∈ {10..15}` into `L43.E10..E15.Close6.close6`. Exact match.
- `C5` (`E = 10`): `Main9.lean:62-65` calls `close5_of` (`Glue5.lean:18-26`, using `Full5.full5 : ∀ qm < 2^10, popc 10 qm = 10 → qm = 1023` and `HypJ.to5`) on `BadQ.relabel K5_10.all [0,1,2,3,4] (by decide +kernel)`. Exact match.
- `C8` (`10 ≤ E ≤ 13`): `Main9.lean:66-72` splits `E ∈ {10..13}` into `L43.E10..E13.Close8.close8`. Exact match.
- No reachable `E` is omitted in any branch.

### 1.3 Soundness of `BadQ`, `CoreA`, `relabOK`, and `Aut` Transport

- `BadQ.relabel` (`BadQ.lean:46-50`) and `CoreA.relabel` (`BadQ.lean:77-81`): `relabOK_spec` (`BadQ.lean:33-44`) extracts range (`τ a < q`), injectivity on `< q`, adjacency preservation (`adjQ L a b = adjQ cq (τ a) (τ b)`), and vertex-bound `∀ p ∈ L, p.1 < q ∧ p.2 < q`. Composing `e' := fun a => e (τ a)` in `HypJ.relabel` (`QGlue.lean:142-148`) satisfies `C.Adj (e' a) (e' b) ↔ adjQ cq (τ a) (τ b) = true ↔ adjQ L a b = true` (direction of `τ` is exact, not inverted).
- `HypJ.qh_sum` (`BadQ.lean:53-64`) and `close7_of` (`BadQ.lean:104-117`): instantiates `H.toHyp [nC 0, nC 1, nC 2, nC 3]`, bounds each `nC x ≤ A` via `qh_bound` (`QH.lean:125-145`), giving `need ≤ 4 * A`. Restricting `C` to `Cres C e 7 (cqOf c)` preserves `SC`, `nC` (since `uu x ∉ Q`), and `need = 37 + |F| - E ≥ 37 - E > 4 * A` (no `Nat` underflow since `E ≤ 17 < 37`).
- `K4D9P.Aut.job_aut` (`Aut.lean:50-81`): `Hyp.relabel` transports `Hyp G C uu e q cq F m` along `σ ∈ Aut(F)` to `Hyp G C (uu ∘ σ) e q cq F (permV σ m)` using `Uset (uu ∘ σ) = Uset uu` and `(permV σ m)[x] = m[σ x] ≤ nC C uu (σ x) = nC C (uu ∘ σ) x`. Sound.
- `K4D9P.GoN.goN_sound` (`GoN.lean:12-63`): proves width-generic completeness of `go6` (`Q6.lean:76-79`) at `N = 13` for `PQ8_leaf` (`Glue8.lean:178-180`). Sound.

**Task (1) Findings:**
- **INFO** (`K4D9P/Cell43/MainCore9.lean`, `Comp9.lean`, `BadQ.lean`, `Main9.lean`, `Glue5.lean`, `Glue6.lean`, `Glue8.lean`, `Aut.lean`): No soundness, vacuity, or coverage gaps found in the `(4,3)` glue layer. All `Δ = 9` constants (`deg ≤ 9`, `capU = 9 - (3 - dF)`, `need = 37 + |F| - E`, `C.card ≤ 42`) are propagated consistently through `Check`, `World`, `Box`, `Sound`, `R6`, `K7`, and `MainCore9`.

---

## Task (2): `gen_link9.py` and Generated `K4D9P.L43.*` Modules

Audited `k4d9/cell43/gen_link9.py:1-374`, `k4d9/cell43/common.py:1-43`, and ran independent Python verification across **all** generated files under `K4D9P/L43/` (not just a sample):

1. **`REPS` consistency:** Verified `K4D9P/Cell43/Pat.lean:32-33` `REPS` matches `common.REPS` (`networkx.graph_atlas_g()` 4-vertex graphs `gi = 8..18`) edge-for-edge and index-for-index (11/11).
2. **`Cls0..Cls23` (`gen_link9.py:81-89`):** Independently recomputed `boxVecs`, `closesU`, `need = 37 + |F| - E`, and residual `R_{E}_{r}` for all `17 × 11 = 187` pairs `(E, r)` (`E = 0..16, r = 0..10`) and matched against all emitted `Cls*.lean` files: **187/187 exact match**, and all 110 pairs with `E ≤ 9` have `R = []` (matching `CloseLow.lean:28-142`).
3. **Canonical QH cores `Core/R0..R4` (`gen_link9.py:210-222`):** Independently verified `cqOf(mask) == cq`, `pv`, 7-path coverage outside `Lf`, 6-path coverage on covering pairs of `Lf × Lf`, and `popc 7 S ≤ A` for all 5 reps: `R0` (`44336`, `A=3`, `a5`/`a4`), `R1` (`48177`, `A=5`, `a5`), `R2` (`48752`, `A=5`, `a5`), `R3` (`49058`, `A=4`, `a5`/`a4`), `R4` (`63378`, `A=4`, `a5`/`a4`).
4. **7-vertex `E10..E17` `Close7`, `K*`, `S*` (`gen_link9.py:232-269`):** Verified every `Close7.lean` signature (`E`, `need = 37 + |F| - E`, `popc 21 = E`), verified `hk` and `hs` flattened lists equal `K4D9P.QT.E<E>.Data.{cores,survs}` verbatim, verified `4 * A < 37 - E` (`A = 5` for `E = 10..16`, `A = 4` for `E = 17`), verified `relabOK(7, τ, cqOf(rep), cqOf(core))` on all **2,226** core entries across `K*`, and verified every survivor across `S*` (**1,839** `Surv7.ofBad` relabellings + **153** `Surv7.ofIso` isolated-vertex witnesses; `E17` has 0 survivors and 22 `A ≤ 4` cores).
5. **6-vertex `E10..E15` `Close6`/`L6_*` and 5+3 `E10..E13` `Close8`/`L8_*` (`gen_link9.py:271-304`):** Parsed every `PQ6_node` / `PQ8_node` tree in `Close6`/`Close8`, verified exact low-bit partition of all `C(15, E)` (**4,944** masks: 4,938 `ofBad` + 6 `ofIso`) and `C(13, E)` (**378** masks: 344 `ofBad` + 34 `ofIso`), and independently recomputed `cq6Of`/`cq8Of`, `relabOK`, and isolated-vertex adjacency for every single mask: **0 discrepancies**.
6. **Jobs `L43/J/<Q>.lean` and `F<r>.lean` (`gen_link9.py:167-201`):** Checked all **287** `J/<Q>.lean` modules (286 `(4,3)` Q-graphs + `K5_10`; `noQ = 1,766`, `aut = 1,391`, `qh = 0`), verified `Aut(F)` orbit coverage of `R_{E}_{r}` for all 1,391 `F<r>.lean` files, verified every `qs43.json` graph is simple/loopless on `{0..q-1}`, and verified all **4,890** leaf references (`4,889` `K4D9P.V.*.Comb*` `theorem closed` + `1` `K4D9P.K25.Final.not_hyp` for `10|C7_10_289|12|6,8,8,8`) exist on disk and match `(q, cq, F, m)` exactly: **0 missing, 0 mismatches**.

**Task (2) Findings:**
- **INFO** (`k4d9/cell43/gen_link9.py:1-374`): No generator weakness or statement-weakening bug found. Furthermore, even if `gen_link9.py` emitted a wrong `E`, `r`, `need`, `A`, mask, or permutation, the Lean kernel checks `hk`/`hs`/`go6`/`relabOK`/`classOK`/`job_aut`/`4 * A < 37 - E` and rejects any mismatch against `MainCore9`'s `HypJ` type.
- **INFO** (`K4D9P/QT/E10/Root.lean:3-732`, `K4D9P/L43/E10/Close7.lean`): Note operationally (not a soundness issue) that `QT.E10.Root` retains 730 flat `public import`s (unlike the 2-level `S`-layer discussed in `DESIGN_B1_LINK.md:308-310`); if already compiled under the memory cap this has zero mathematical effect.


---

## Task (3): `(4,2)` Cell (`comp_shape9_2`, `cell42_d9`)

Audited `K4D9P/Cell42/Comp.lean:24-86`, `K4D9P/Cell42/Main.lean:21-72`, `K4D9P/L43/J/K5_10.lean`, `K4D9P/L43/J/K5_10/{F4,F5}.lean`, `K4D9P/V/K5_10/{G12_6888,G13_7779}/Comb0.lean`.

- **`comp_shape9_2` (`K4D9P/Cell42/Comp.lean:24-86`):** Given `compHalfSum (H, U) = 2` and `10 ≤ E`:
  - If some component `c0` has `c0.supp.ncard / 2 = 2`, all other components have `ncard / 2 = 0` (`≤ 1` vertex, 0 edges), so `Wset C U ⊆ cset c0`. Since `c0.supp.ncard ∈ {4, 5}` (and `4` gives `E ≤ C(4,2) = 6 < 10`), `c0.supp.ncard = 5`, hence `(Wset C U).card ≤ 5`.
  - If all components have `ncard / 2 ≤ 1`, then `E ≤ ∑ 3 * (ncard / 2) = 3 * 2 = 6 < 10`, contradiction.
  - Proof is complete and exact.
- **Validity of reusing `(4,3)` accounting (`need`, `caps`) at `T = 2` (`K4D9P/Cell42/Main.lean:21-72`):**
  - Neither `acct` (`Count.lean:38-101`), `need = 37 + |F| - E`, `capU F x = 9 - (3 - dF F x)` (`NO_cap` in `World.lean:112-152`), `HypJ`/`Hyp`/`HypU`, `CloseLow`, `close5_of`, nor `K5_10.all` depend on `T = 3`: they depend exclusively on `SC G C`, `¬ C_8 ⊑ G`, `∀ v, G.degree v ≤ 9`, `|U| = 4`, `Q ∩ U = ∅`, and `43 ≤ C.card`.
  - `hT : compHalfSum = 2` is used **only** to invoke `comp_shape9_2` (line 56), giving `|Wset| ≤ 5`. Combined with `5 ≤ |Wset|` (`avoid_le_choose` + `C(4,2) = 6 < 10`), this forces `|Wset| = 5`, `E = 10` (`C(5,2) = 10`), and `popc 10 (qm5Of H e) = 10`, hence `Q = K_5` (`close5_of` + `Full5.full5`).
  - `K4D9P.L43.J.K5_10.all` closes `r ∈ {0..3, 6..10}` by `noQ_close` (`R = []`) and `r = 4` (`F = K_3+K_1`, `m = [6,8,8,8]`) and `r = 5` (`F = K_{1,3}`, `m = [7,7,7,9]`) by `job_aut` + `K4D9P.V.K5_10.{G12_6888,G13_7779}.closed` (both `wf = true` and `check43 = false` verified).

**Task (3) Findings:**
- **INFO** (`K4D9P/Cell42/{Comp,Main}.lean`): Sound and valid reuse of `(4,3)` accounting at `T = 2`. (Note: both files use `namespace K4D9P.Cell43`, which is harmless and matches `K4D9F/C42.lean:17`.)

---

## Task (4): `(5,0)`, `(5,1)`, and `(6,0)` Cells

### 4.1 Cell `(5,0)` (`K4D9F/Cell50.lean`)

Audited `K4D9F/Cell50.lean:19-136` against `K4D10F/Cell51.lean:18-332`.

- `card_filter_U_add_inducedEdges_le9` (`Cell50.lean:42-106`) proves `|{e ∈ C : e meets S}| + e(G[S]) ≤ |S| * Δ` for arbitrary `Δ` (exact copy of the private lemma in `K4D10F/Cell51.lean`).
- `nx_lb9` (`Cell50.lean:109-116`) applies it to `U.erase x` with `Δ = 9` plus Δ-free `meet_split` and `meet_avoid`, giving `|C| ≤ |C avoiding U| + 9(|U| - 1) + n_x`.
- In `cell50_9` (`Cell50.lean:118-136`): under `|U| = 5`, `T = 0`, `hsp`, `|C| + e(G[U]) ≤ 5 * 9 + hD 0 = 45`, and violation `43 ≤ |C|`:
  - `avoid ≤ hD 0 = 0`, so `nx_lb9` yields `43 ≤ 0 + 36 + n_x ⇒ n_x ≥ 7` for all `x ∈ U`.
  - `43 + e(G[U]) ≤ 45 ⇒ e(G[U]) ≤ 2` (weakened at line 130 to `hE : e(G[U]) ≤ 3` to match `exists_erase_le1`).
  - `exists_erase_le1` + `pick_cycle` produce a 4-subset `U.erase v` carrying a cyclic 4-tuple of non-edges with `n_i ≥ 7 ≥ 6`, closed by Δ-free `K4D10F.c4_cyc` (Sharp Lemma gives `≥ 4` outside common neighbours per non-edge ⇒ greedy 4 distinct connectors ⇒ `C_8`).
- Arithmetic and proof are 100% sound.

### 4.2 Cells `(5,1)` and `(6,0)` (`K4D9V.*`, `w51d9/*`, `K4D9X.*`, `w60d9/*`)

Audited `K4D9V/{Defs,Var,T00..T12,Graph}.lean`, `w51d9/{s5_9,gen5_9}.py`, `K4D9X/{Defs,Var,T00..T89,Graph}.lean`, `w60d9/{s6_9,gen6_9}.py` and compared against `K4D10X/{Defs,Graph}.lean`, `K4D10V/{Defs,Graph}.lean`, `w60d10/{s6,gen6}.py`.

- **Exact graph derivability of `W59H` (`K4D9V/Defs.lean:19-42`, `K4D9V/Graph.lean:111-190`):**
  - `|U| = 5`, `T = 1`, `Δ ≤ 9`, `7-sparse`, `43 ≤ |C|`.
  - `avoid ≤ hD 1 = 3`; `deg_U(u i) + 1 + d_F(i) = 5 ⇒ deg_U(u i) = 4 - d_F(i)`; `2 e(G[U]) ≤ ∑ deg_U = 20 - 2|F| ⇒ e(G[U]) ≤ 10 - |F|`.
  - `43 ≤ |C| ≤ (10 - |F|) + Σ n_i + 3 ⇒ 30 + |F| ≤ Σ n_i` (`W59H.h1`).
  - `n_i + deg_U(u i) ≤ 9 ⇒ n_i ≤ 5 + d_F(i)` (`W59H.h20..h24`); since `d_F(i) ≤ 4`, `5 + d_F(i) ≤ 9 = Δ` automatically.
  - `u` sorts `U` by non-increasing `n_x` (`sortRel`), giving `n 4 ≤ n 3 ≤ n 2 ≤ n 1 ≤ n 0` (`W59H.o0..o3`).
- **Exact graph derivability of `W69H` (`K4D9X/Defs.lean:19-49`, `K4D9X/Graph.lean:111-193`):**
  - `|U| = 6`, `T = 0`, `Δ ≤ 9`, `7-sparse`, `43 ≤ |C|`.
  - `avoid ≤ hD 0 = 0`; `deg_U(u i) + 1 + d_F(i) = 6 ⇒ deg_U(u i) = 5 - d_F(i)`; `2 e(G[U]) ≤ 30 - 2|F| ⇒ e(G[U]) ≤ 15 - |F|`.
  - `43 ≤ |C| ≤ (15 - |F|) + Σ n_i + 0 ⇒ 28 + |F| ≤ Σ n_i` (`W69H.h1`).
  - `n_i + deg_U(u i) ≤ 9 ⇒ n_i ≤ 4 + d_F(i)` (`W69H.h20..h25`); since `d_F(i) ≤ 5`, `4 + d_F(i) ≤ 9 = Δ` automatically (so `min(9, 4 + d_F)` in `s6_9.py:17` is identical to `4 + d_F`).
  - `u` sorts `U` by non-increasing `n_x`, giving `n 5 ≤ ... ≤ n 0` (`W69H.o0..o4`).
- **Are `W50Closes` / `W60Closes` Δ-free?**
  - **YES.** Both `K4D10V.W50Closes` (`K4D10V/Defs.lean:25-30`) and `K4D10X.W60Closes` (`K4D10X/Defs.lean:23-28`) state only that a simple cycle of length `L ≥ 3` with `eL.length = 8 - L` non-edges and SDR capacities `t + 3 ≤ n` at both ends of step `eL[t]` is impossible. Their graph-side proofs (`K4D9V/Graph.lean:50-94`, `K4D9X/Graph.lean:50-94`) use only `IsC2kFree G 4`, `IsStrongCliqueSet G C`, `KGLow.c2k_of_simpleCycle_2k_list`, and `KGLow.common_neighbors_ge_of_nonadj_sharp` — **zero dependence on `hdeg` / `Δ`**.
  - Lemma K4P (`K4Cl`, which hardcoded `Δ = 10` in `K4D10V`/`K4D10X`) has been completely removed from `W59H`, `W69H`, `K4D9V/Graph.lean`, and `K4D9X/Graph.lean` (verified: 0 occurrences of `hK4`/`K4Cl`/`K4PCl`/`k4cl_of`/`k4sl` across all 16 `K4D9V` and 93 `K4D9X` Lean files).
- **Exact match between `s5_9`/`s6_9` search and Lean trees:**
  - Inspected `w51d9/tree5_30_0_0.pkl` (`63 empty + 93 close:cyc = 156 leaves`, 0 K4P/K4P′/LQ/nsplit/OPEN) and `w60d9/tree6_9.pkl` (`222 empty + 867 close:cyc = 1,089 leaves`, 0 K4P/nsplit/OPEN).
  - Exhaustively tested **all** `2^10 = 1,024` 5-vertex graphs and **all** `2^15 = 32,768` 6-vertex graphs against the exact `W59H`/`W69H` inequalities (`n` antitone, `n_i ≤ BASE + d_F(i)`, `Σ n ≥ NEED + |F|`) and verified every leaf closure independently: **0 failures**.
  - Verified linear import chains `Var → T00 → … → T12` (`K4D9V`) and `Var → T00 → … → T89` (`K4D9X`), and verified all 10 (`K4D9V`) and 20 (`K4D9X`) cycle variants called in `T*` are defined in `Var.lean`.

**Task (4) Findings:**
- **BLOCKING** (`k4d9/lean_probe/src/K4D9V/Graph.lean:184`, `k4d9/lean_probe/src/K4D9V/T12.lean:78`, `k4d9/w51d9/gen5_9.py:92`): **Undefined root theorem `w5_` in `K4D9V.Graph` (compilation failure, breaking `K4D9V.Graph` and `K4D9F.B5`).**
  - `w51d9/gen5_9.py:92` calls `g.emit("w6_", t, [])` (copy-pasted from `gen6.py`), so `K4D9V/T00..T12.lean` define `w6_*`, with root theorem `K4D9V.T12.lean:78` named `theorem w6_`.
  - `K4D9V/Graph.lean:184` invokes `refine w5_ (n := fun i => (extNbrs C U (u i)).card) ...`, but `w5_` is not defined anywhere in `K4D9V` or any of its imports.
  - *Fix:* Change `K4D9V/Graph.lean:184` `w5_` → `w6_` (1-token fix), or change `w51d9/gen5_9.py:92` `"w6_"` → `"w5_"` and regenerate `K4D9V/T00..T12.lean`.
- **MINOR** (`k4d9/w51d9/s5_9.py:12`, `k4d9/w60d9/s6_9.py:53,58`): Stale Δ = 10 Lemma K4P/K4P′ thresholds (`THR={'k4':10,'k4p':9}` and `sum(rs) > 10`) remain in dead code behind default `NOK4 = 1`. Harmless for the emitted trees (0 K4P leaves, and `gen5_9.py:69`/`gen6_9.py:69` raise an exception on `'k4'`), but would emit unsound leaves if rerun with `NOK4=0`.
- **MINOR** (`k4d9/w51d9/s5_9.py:1-2`, `k4d9/w51d9/gen5_9.py:2,105`, `k4d9/w60d9/s6_9.py:1-3`, `k4d9/lean_probe/src/K4D9V/Var.lean:6`, `k4d9/lean_probe/src/K4D9V/Graph.lean:50`): Copy-paste docstrings/theorem name from Δ = 10 / 6-vertex files (e.g., `K4D9V.Graph.w60Closes_of_graph` proves `W50Closes`, `K4D9V/Var.lean:6` says `(6,·) tree`, `s6_9.py:1-3` says `Δ=10 ... 32 + |F|`). Purely cosmetic.

---

## Task (5): `K4D9F` Statements and Non-Vacuity (`MainC`, `Frame`, `C43`, `Main12`, `Cell50`, `C42`, `B5`)

Audited `K4D9F/{MainC,Frame,C43,Main12,Cell50,C42,B5}.lean` plus `K4D10F/{Frame,Acct,Ext}.lean`.

- **`K4D9F/Frame.lean:19-98`:** `k7c_dense9` proves `C.card ≤ 42` from a 7-set spanning `≥ 18` `C`-edges via `K4D10M.K7.k7c` at `Δ = 9`; `frame9` derives `C.card ≤ 42 ∨ (7-sparse ∧ |C| + e(G[U]) ≤ 9|U| + hD T)` using Δ-parametric `card_edgeFinset_add_inducedEdges_le_delGraph ... 9` and Δ-free `ext_le` (`hD = [0, 3, 10, 17, 23, 30, 36, 49]`).
- **`K4D9F/MainC.lean:20-62`:** `OpenCell9 G C hC u t` has the exact right hypotheses (`U.card = u`, `compHalfSum = t`, 7-sparsity, `|C| + e(G[U]) ≤ 9u + hD t`) and target `C.card ≤ 42`. Checked all 36 pairs `u + t ≤ 7`: exactly the 23 cells with `9u + hD t ≤ 42` close by `omega`, and `OpenCells9` lists the exact 13 remaining cells `(0,7), (1,6), (2,5), (3,3), (3,4), (4,2), (4,3), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0)`. None of the hypotheses of `le42_of_cells` are vacuous or unsatisfiable (hairy `K_7` on 28 vertices satisfies `IsC2kFree G 4`, `IsStrongCliqueSet G C`, `∀ v, G.degree v ≤ 9`, and achieves `|C| = 42`).
- **`K4D9F/C43.lean:15-17`:** `openCell9_43` states exact `OpenCell9 G C hC 4 3` via `K4D9P.Cell43.cell43_d9` (stronger, does not even consume `hsp`/`hb`).
- **`K4D9F/C42.lean:15-17`:** `openCell9_42` states exact `OpenCell9 G C hC 4 2` via `K4D9P.Cell43.cell42_d9` (stronger, does not consume `hsp`/`hb`).
- **`K4D9F/Cell50.lean:118-136`:** `cell50_9` states exact `OpenCell9 G C hC 5 0`.
- **`K4D9F/Main12.lean:16-23`:** `le42_of_cells12` discharges `(4,3)` (`openCell9_43`) and requires the exact other 12 `OpenCell9` cells.
- **`K4D9F/B5.lean:21-40`:** `openCell9_50` (`(5,0)`), `openCell9_51` (`(5,1)` via `K4D9V.cell51_9'`), `openCell9_60` (`(6,0)` via `K4D9X.cell60_9'`), and `le42_of_cells9` discharge `(4,2)`, `(5,0)`, `(5,1)`, `(6,0)` in the exact right slots of `OpenCells9` and leave the exact 9 remaining cells `(0,7), (1,6), (2,5), (3,3), (3,4), (4,3), (5,2), (6,1), (7,0)`. (Blocked from compiling only by the `BLOCKING` `w5_`/`w6_` bug in `K4D9V/Graph.lean:184`.)
- Scanned all 137 core/B5/F files and all 1,868 `K4D9P/L43/**/*.lean` files: **0 missing imports**, **0 occurrences** of `sorry`, `admit`, `native_decide`, `axiom`, or `unsafe` in code.

**Task (5) Findings:**
- **INFO** (`K4D9F/{MainC,Frame,C43,Main12,Cell50,C42,B5}.lean`): All `OpenCell9` `(u, t)` parameters, `OpenCells9` slot assignments, and `le42_of_cells*` statements are exact and non-vacuous. (`K4D9F/B5.lean:6,27` is downstream of the `BLOCKING` compile bug in `K4D9V/Graph.lean:184`.)

---

## Summary of Findings

| Severity | Location | Description |
|---|---|---|
| **BLOCKING** | `k4d9/lean_probe/src/K4D9V/Graph.lean:184`, `K4D9V/T12.lean:78`, `k4d9/w51d9/gen5_9.py:92` | `K4D9V/Graph.lean:184` calls undefined theorem `w5_`, while `gen5_9.py:92` emits `theorem w6_` in `K4D9V/T12.lean:78`. Prevents `K4D9V.Graph` (`(5,1)`) and `K4D9F.B5` (`le42_of_cells9`) from compiling. 1-line fix (`w5_` → `w6_` in `Graph.lean:184`, or `"w6_"` → `"w5_"` in `gen5_9.py:92` + regenerate `K4D9V/T00..T12.lean`). |
| **MINOR** | `k4d9/w51d9/s5_9.py:12`, `k4d9/w60d9/s6_9.py:53,58` | Unused Δ = 10 K4P/K4P′ thresholds (`10`, `9`) remain behind default `NOK4=1`; harmless as shipped (0 K4P leaves, generator raises on `'k4'`), unsafe only if rerun with `NOK4=0`. |
| **MINOR** | `k4d9/w51d9/{s5_9.py:1-2,gen5_9.py:2,105}`, `k4d9/w60d9/s6_9.py:1-3`, `K4D9V/{Var.lean:6,Graph.lean:50}` | Cosmetic copy-paste docstrings and theorem name `w60Closes_of_graph` (for `W50Closes`) from Δ = 10 / 6-vertex templates. |
| **INFO** | `K4D9P/Cell43/*`, `K4D9P/Cell42/*`, `K4D9P/L43/*`, `K4D9F/*`, `K4D9X/*`, `K4D9V/Defs,Var,T00..T12` | Zero mathematical, soundness, vacuity, or coverage errors found across `(4,3)` glue, all 1,868 `L43` generated modules (all 187 `Cls`, 5 `Core/R*`, 2,226 cores, 1,992 7v / 4,944 6v / 378 5+3 masks, 287 `J/*` jobs, 4,890 `Comb`/`K25` targets verified), `(4,2)`, `(5,0)`, `(5,1)` tree (all 1,024 5v graphs verified), `(6,0)` tree (all 32,768 6v graphs verified), and `K4D9F` statements. |

Lean review 3: FAIL — 1 BLOCKING compile bug (`K4D9V/Graph.lean:184` calls undefined `w5_` while `K4D9V/T12.lean:78` / `w51d9/gen5_9.py:92` defines `w6_`, blocking `K4D9V.Graph` and `K4D9F.B5`); mathematically `(4,3)` link glue, `gen_link9.py`, `(4,2)`, `(5,0)`, `(5,1)`, `(6,0)`, and `K4D9F` statements are sound with 0 mathematical/vacuity/coverage errors.
