Neon design of the K4D9 NU-generic genU layer; not a proof; native review pending

# NU-Generic Port of the K4D9P Certificate Layer (`K4D9U`) for Δ = 9

## Executive Summary

At $\Delta(G) \le 9$ ($G$ $C_8$-free, $C \subseteq E(G)$ a strong clique, goal $|C| \le 42$), cell `(4,3)` ($|U| = 4$) is formalized by the `K4D9P` certificate layer with `u = 4` hard-coded. Four open cells remain at other values of $u = \mathrm{NU} \in \{3, 5, 6\}$:

| Cell | `NU` | $T$ | Accounting `need` | Pre-genU Closers | Residual `genU(NU)` Jobs | Total Leaves | Verdict |
|---|---:|---:|---|---|---:|---:|---|
| `(3,3)` | 3 | 3 | $40 + \|F\| - E$ | `K4D9F.k7c_dense9` ($E \ge 18$), `QT.E16/17` (`QH`), **hand lemma `k6_in_33`** | **0** (or 1 job / 59 lv without `k6_in_33`) | **0** (59) | Closes with `QH` + 1 ~60-line hand lemma |
| `(6,1)` | 6 | 1 | $28 + \|F\| - E$ | `K4D9X.cell60_9` ($E = 0$), `w6 + K4PCap` ($E = 1$: 0 surv), `rB` (`ext6`) | **16** orbit jobs (`23` w/o `rB`) | **5,143** (`9,399`) | 16/16 CLOSED, 0 OPEN, 0 `full_only` |
| `(5,2)` | 5 | 2 | $33 + \|F\| - E$ | `K4D9V.cell51_9` ($E \le 3$), `w5 + K4PCap` ($E = 4$: 0 surv), `w5 + Lemma Q(E7)` ($E \ge 8$: 0 surv) | **110** orbit jobs (`169` w/o `rB`) | **15,067** (`28,100`) | 110/110 CLOSED, 0 OPEN, 0 `full_only` |
| `(3,4)` | 3 | 4 | $40 + \|F\| - E$ | `K4D10Y.Q8` ($8\text{v}, E \ge 20$), `SC-cut`, `QH`, `QT.E13..17` (`[3,1]`), `Big34_{8,9}` | **567** orbit jobs across 278 $Q$'s | **72,251** | 567/567 CLOSED, 0 OPEN, 0 `full_only` |

Key architectural findings:
1. **One parametrized namespace `K4D9U` with explicit `(NU : Nat)`** (keeping `K4D9P` untouched for `(4,3)`) covers all four cells cleanly without duplicating ~20 soundness modules per `NU`.
2. **Witness-checked `pt` and `up` tables** replace DFS `ptab` and exhaustive `upEntries`/`upTab` in `mkCtx`. Both tables are used strictly positively (`pt` only asserts path existence, `up` only asserts U-skeleton existence), and exhaustive `upEntries` explodes at `NU = 6` (`37,986` `(sq, st)` pairs folded across 324 cells), while DFS `pathEx` blows up on dense $q = 9, 10$ graphs in `(3,4)`. Witness checking reduces `Pt` to 1 tiny Core module per $Q$ and `Up` to 1 tiny Core module per $(F, m)$ at all `NU`.
3. **Zero `full_only` leaves and zero R6 needed**: across all `693 + 1` orbit jobs in `(3,3)`, `(3,4)`, `(5,2)`, `(6,1)`, every non-cheap leaf closes by `.fullD` (`wD` / cover-DFS `covD`), never touching `List.range (2 ^ q)`, and R6 is never invoked (`0` OPEN under R1–R5).
4. **Relabelling architecture splits cleanly by `NU`**: `NU = 3` uses `REPS_3` (4 graphs) + `S_3` (6 perms) + `boxVecs` (≤ 74 vectors, 1 Core module); `NU = 5, 6` abandon `REPS`/`boxVecs` (which reaches `32,768` patterns and `353,287` vectors at `NU = 6`) in favor of `K4D9V`/`K4D9X`-style sorted-$n$ decision trees with `K4PCap` (Erratum E4) and single concrete `Hyp.relabelU` dispatches at the 24–38 surviving leaves.
5. **Cell `(3,3)` closes without `K4D9U`**: reusing `K4D9P.QT.E16/E17` + the 5 already-proved `K4D9P.L43.Core.R0..R4.cert` theorems closes 30/31 graphs, and the sole survivor ($K_6$ + pendant at $E = 16$, $F = K_3$, $m = (9,9,9)$) has a clean ~60-line hand proof `k6_in_33`.

---

## 1. Complete Inventory of `u = 4` Dependencies in `K4D9P`

Every file in `k4d9/lean_probe/src/K4D9P/` was audited line-by-line. Below we partition them into (a) purely `NU`-independent modules, and (b) every `NU`-dependent definition/theorem, stating whether the underlying mathematics holds **verbatim** for general `NU` (with $\mathrm{cap}_U(F, x) = 9 - (\mathrm{NU} - 1 - d_F(F, x))$) or **changes mathematically**, and giving exact corrected statements.

### 1.1 Purely `NU`-Independent Modules (Reusable Verbatim)

These files contain zero references to `4`, `16`, `REPS`, `capU`, or `Uset`:
- `K4D9P/PathSpec.lean`: `walkOK`, `lastOf`, `pathEx_sound`, `pjRaw_sound`, `get3_ptab_sound` (Q-graph paths only; replaced/simplified further by witness checking in §2.2).
- `K4D9P/UPathG.lean`: `vchain`, `vchain_append`, `c8_of_vchain`, `sortBy`, `greedy`, `cpsOf`, `expand_len`, `expand_nodup`, `expand_vchain`, `expand_head`, `expand_last` (completely generic over vertex type `V` and arbitrary list lengths!).
- `K4D9P/QHSplit.lean`: `qhPairs`, `qhCert_intro` (pure Q-graph `qhCert` splitter).
- `K4D9P/QDefs.lean`, `K4D9P/QTree.lean`, `K4D9P/QGlue.lean`, `K4D9P/Q5.lean`, `K4D9P/Q6.lean`, `K4D9P/GoN.lean`: pure Q-mask / degree-sorting / `PQ` tree machinery (note: `QGlue.sorted_setup` wraps `HypJ.relabel` on $Q$-labels only, so only its `HypJ` type signature picks up the `NU` parameter).
- `K4D9P/Cell43/Count.lean`: `count_gen`, `count_genC`, `avoid_le_choose`, `wset_cover`, `wset_notU`, `hiso_of` (generic over any `Finset V` `U`, independent of `U.card`).
- `K4D9P/Bits.lean`: **all theorems except `bmask_bit`** (`mem_iff_testBit`, `mem_maskOf`, `popc_eq`, `and_ne_zero`, `maskOf_lt`, `popc_cntR`, `cntR_le`) are completely `NU`-independent.

### 1.2 Master Table of `u = 4`-Dependent Definitions & Theorems

Legend for "Math status":
- **Verbatim**: Same mathematical argument holds for every `NU ≥ 1` (with `capU = 9 - (NU - 1 - dF)` and `2^NU` bitmasks).
- **Math changes**: The mathematical statement, case space, or proof structure genuinely changes as `NU` varies.
- **Scaling/perf change**: Mathematically valid verbatim, but the `u = 4` implementation hits a combinatorial cliff at `NU = 5, 6` or `q = 9, 10` and must be redesigned.

| File | Symbol(s) | Hard-coded `u = 4` dependency | Math status | Exact corrected statement / change |
|---|---|---|---|---|
| `Check.lean` | `capU` (L38) | `9 - (3 - dF F x)` (`3 = 4 - 1`) | **Verbatim** | `def capU (NU : Nat) (F : List (Nat × Nat)) (x : Nat) : Nat := 9 - (NU - 1 - dF F x)` (exact for $1 \le \mathrm{NU} \le 10$: `NU=3: 7+dF`, `4: 6+dF`, `5: 5+dF`, `6: 4+dF`; note Nat subtraction `NU - 1 - dF` is valid because `dF F x ≤ NU - 1` whenever `Fdeg` holds). |
| `Check.lean` | `cSL` (L40) | None (`min (m.getD x 0) (m.getD y 0) - 2`) | **Verbatim** | Unchanged; takes `F, m, x, y`. |
| `Check.lean` | `rB` (L43) | `(List.range 4).foldl` | **Verbatim** | `def rB (NU : Nat) (F : List (Nat × Nat)) (m : List Nat) (x y : Nat) : Nat := (List.range NU).foldl (fun best v => if v != x && v != y && isF F x v && isF F y v then max best (cSL F m x v + cSL F m y v - capU NU F v) else best) (cSL F m x y)`. **Crucial**: applies to ALL $x \ne y < \mathrm{NU}$, including $G[U]$-edges $(x,y) \notin F$! |
| `Check.lean` | `seqs`, `upEntries`, `upTab` (L64–86) | `List.range 4` in `seqs` (vertex range), `List.range 4` in `upEntries` ($L \in 1..4$), `List.range 4` in `upTab` | **Math + Scaling change** | Mathematically, U-paths can use $L \in 1..\min(\mathrm{NU}, 7)$ distinct U-vertices with $k = L + nc \le 7$ (so at `NU=5,6`, paths with $L=5,6$ appear!). **Scaling**: exhaustive `upEntries` has `37,986` pairs at `NU=6`, so replace DFS `upTab` with witness-checked `upWitOK NU F m uw up` (§1.3.3 & §2.2). |
| `Check.lean` | `Ctx`, `mkCtx` (L94–128) | `r1forb` uses `List.range 16`, `uv/4`, `uv%4`; `r2bad`, `conf` use `List.range 4` | **Verbatim** | Add `nu : Nat` field to `Ctx`; `r1forb` folds over `List.range (NU * NU)` with `u := uv / NU`, `v := uv % NU` (bit width $\le 36$ at `NU=6`); `r2bad` / `conf` map over `List.range NU`. Pass witness-checked `pt, up` (`mkCtxT`). |
| `Check.lean` | `Ctx.r1` (L131) | `List.range 16`, `uv / 4`, `uv % 4` | **Verbatim** | `(List.range (c.nu * c.nu)).all fun uv => !(mem f uv && mem la (uv / c.nu) && mem lb (uv % c.nu))`. |
| `Check.lean` | `Ctx.bmask` (L135) | `List.range 4` | **Verbatim** | Replace `List.range 4` with `List.range c.nu`. |
| `Check.lean` | `Ctx.wcheck` (L157) | `List.range 4` (4×), `popc 4` (1×) | **Verbatim** | Replace `List.range 4` → `List.range c.nu`, `popc 4` → `popc c.nu`. Keep `popc c.q` on Q-masks! |
| `Check.lean` | `Ctx.recL` (L170) | `List.range 16`, `popc 4` | **Verbatim** | Replace `List.range 16` → `List.range (2 ^ c.nu)` (`NU=3: 8`, `5: 32`, `6: 64`), `popc 4` → `popc c.nu`. |
| `Check.lean` | `check43` (L181) | Hard-coded `mkCtx` | **Verbatim** | `def checkU (NU q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (pt up) : Bool := (mkCtxT NU q cq F m pt up).recL ...` (or parametrized via `c : Ctx` directly in `not_hyp_of_certX`). |
| `CtxT.lean` | `mkCtxT`, `mkCtx_eq`, `prow`, `ptab_eq` | Same `4`/`16` as `mkCtx` | **Scaling change** | Replace `ptab`/`upTab` equality proofs with `ptWitOK q cq pw pt = true` and `upWitOK NU F m uw up = true` (§2.2). |
| `Cert.lean` | `cond`, `r2ok`, `chk`, `wcheck_cap`, `wcheck_r2`, `chk_sound`, `recL_cons` | `popc 4`, `u < 4`, `List.range 16` | **Verbatim** | `popc c.nu`, `u < c.nu`, `List.range (2 ^ c.nu)`. |
| `CertX.lean` | `wD`, `mem_bmask`, `capE_sound`, `capAny_sound`, `r2E_sound`, `capAny`, `r2Eok`, `chkX`, `recL_consX` | `popc 4`, `List.range 4`, `u < 4`, `List.range 16` | **Verbatim** | `popc c.nu`, `List.range c.nu`, `u < c.nu`, `List.range (2 ^ c.nu)`. `covD`, `DF`, `adm_DF`, `hamfree_subX`, `compat_sub` are already `NU`-independent! |
| `R6B.lean` | `cap6`, `r6all`, `recL6`, `chkX6`, `recL6_consX` | `popc 4`, `List.range 4`, `List.range 16` | **Verbatim** | `popc c.nu`, `List.range c.nu`, `List.range (2 ^ c.nu)`. `selfOK` is completely `NU`-independent. (**Optional**: 0 jobs need R6.) |
| `Bits.lean` | `bmask_bit` | `List.range 4` (`v < 4`) | **Verbatim** | Parameterize `v < c.nu` and `List.range c.nu`. |
| `TabSpec.lean` | `r1forb_bit`, `r2bad_bit`, `conf_bit`, `h7_bit` | `u < 4`, `v < 4`, `4 * u + v < 16`, `List.range 4` | **Verbatim** | `u < NU`, `v < NU`, `NU * u + v < NU * NU` (using `(NU * u + v) / NU = u` and `(NU * u + v) % NU = v` for `v < NU`, `NU > 0`). Works directly on `mkCtxT NU q cq F m pt up`! |
| `UpSpec.lean` | `USkel`, `upTab_sound`, `getN3_upTab_sound` | `x < 4`, `List.range 4` | **Math + Scaling change** | `USkel NU F m u v k s` has `∀ x ∈ sq, x < NU` and arbitrary `sq.length ≥ 1` (not bounded by 4). `upWitOK_sound` checks witness list `uw` directly against `up` in ~40 lines instead of unfolding `upEntries`! |
| `UPathS.lean` | `upath_G` | `u < 4`, `v < 4`, `x < 4` | **Verbatim** | Replace `< 4` → `< NU`, `Uset` → `Uset NU`, `HypU` → `HypU NU` (all core chain lemmas live in `UPathG`, already generic). |
| `World.lean` | `Uset`, `HypU`, `Hyp`, `NO`, `XS`, `mem_Uset`, `XS_U`, `XS_sl`, `cSL_le`, `NO_cap`, `XS_rB` | `Finset.range 4`, `< 4`, `List.range 4`, `3` in `hcount`, 4-way `rcases` in `NO_cap` | **Verbatim** | Add `(NU : Nat)` parameter to `Uset`, `HypU`, `Hyp`, `NO`, `XS`. In `NO_cap`, replace the 4-way `rcases` for `((List.range 4).filter (· != v)).length = 3` by a 6-line induction lemma `range_filter_ne_len (NU v : Nat) (hv : v < NU) : ((List.range NU).filter (· != v)).length = NU - 1`. |
| `R1.lean` | `lamN`, `lamN_lt`, `mem_lamN`, `r1_ok`, `deg_ok`, `nbr_split`, `cnt_eq`, `nW_le` | `List.range 4`, `u < 4`, `2 ^ 4` (`16`) | **Verbatim** | `lamN NU G uu e a := maskOf NU (fun u => decide (G.Adj (uu u) (e a)))`, `lamN_lt : lamN NU ... < 2 ^ NU`, `u < NU`. `nbr_split` uses `(Uset NU uu ∩ G.neighborFinset (e a)).card = popc NU (lamN NU ...)`, verbatim via `popc_eq` + `uinj`. |
| `W.lean` | `NWC`, `bmask_bad`, `adm_sub`, `compat_ok` | `u < 4`, `v < 4` | **Verbatim** | Replace `< 4` → `< NU`; `r2bad_bit` / `conf_bit` supply the `UPathS.upath_G` witness for any `NU`. |
| `Count.lean` | `free_bound`, `wcheck_true` | `List.range 4`, `popc 4`, `u < 4` | **Verbatim** | Replace `4` → `NU`. `free_bound` sums `9 - popc NU (lamN NU ...) - degQ b`, verbatim. |
| `Sound.lean` | `recL_true`, `not_hyp_of_closed`, `not_hyp_of_certX` | `List.range 16`, `lamN_lt` | **Verbatim** | Replace `16` → `2 ^ NU`; use witness-checked `ptWitOK` / `upWitOK` hypotheses instead of `mkCtx = c`. (Dummy `v0 := uu 0` requires `0 < NU`, automatic for all `NU ≥ 1`.) |
| `R6.lean` | `selfOK_c8`, `fiber_cap`, `r6_true`, `recL6_true`, `not_hyp_of_cert6` | `popc 4`, `u < 4`, `List.range 16` | **Verbatim** | `selfOK_c8` is 100% `NU`-independent; `fiber_cap` / `r6_true` / `recL6_true` change `4 → NU`, `16 → 2 ^ NU`. (**Optional** in `K4D9U`.) |
| `QH.lean` | `qhCert`, `St_in_Lf`, `no_W`, `qh_bound`, `qh_closed` | `u < 4`, `List.range 4` in `qh_closed` | **Verbatim** | `qhCert`, `St_in_Lf` are already `NU`-independent; `no_W`, `qh_bound`, `qh_closed` replace `4 → NU`. |
| `UCyc.lean` | `uOrders`, `cycPairs`, `closesU`, `c8_ucyc`, `closesU_sound` | Hard-coded `L = 4`, 4 connectors, 6 cyclic orders of `{0,1,2,3}` | **Math changes!** | **See §1.3.4**: U-only $C_8$ uses $L \in 4..\min(\mathrm{NU}, 8)$ U-vertices and $nc = 8 - L$ connectors (`NU=3`: impossible; `NU=4`: $L=4$; `NU=5`: $L \in \{4,5\}$; `NU=6`: $L \in \{4,5,6\}$). Replace `c8_ucyc` by witness-checked `uCycOK NU F m o st` proved via `UPathG.expand_*` + `c8_of_vchain`. |
| *(NEW)* `K4PCap.lean` | *(Erratum E4 — absent in `K4D9P`)* | `K4D10M.K4P` used 2-set `Ry + Rz > deg(v)` at $\Delta = 10$ | **Math changes!** | **See §1.3.5**: At $\Delta = 9$ and `NU ≥ 5`, `K4P` (4-set) and `K4P'` (3-set, plus optional 2-set) use `capU NU F v` (`NO_cap`) and `XS_rB` / `XS_sl` inside `NO NU G uu v`. Lives cleanly on `HypU NU`! |
| `Box.lean` | `boxVecs`, `dom_box`, `nC`, `HypJ`, `HypJ.toHyp`, `HypJ.ncap`, `classOK`, `job_core`, `job_qh`, `job_bad` | 4-arg `boxVecs c0 c1 c2 c3`, 4-term sum `nC 0 + nC 1 + nC 2 + nC 3`, `< 4` | **Verbatim** (with list generalization) | `boxVecs : List Nat → Nat → List (List Nat)` + inductive `dom_box` (15 lines); `HypJ.big : need ≤ ∑ x ∈ Finset.range NU, nC NU C uu x`; `classOK` adds `k4pCapOK` alongside `closesU` (or `NU=5,6` bypass `boxVecs` via decision trees, §2.5). |
| `Aut.lean` | `perms4`, `perms4_ok`, `isAut`, `permV`, `permV_getD`, `image_perm4`, `Hyp.relabel`, `job_aut` | Hard-coded 24 perms `perms4`, `List.range 4`, `< 4` | **Verbatim + Scaling change** | `image_perm NU` and `Hyp.relabelU` (allowing changing `F` to `F'` as well as `Aut(F)`!) work verbatim for any `NU`. Do **not** enumerate `perms6` (720) inside `decide`: use witness perm `p` per leaf (`job_aut_wit`) for `NU ≥ 5` (§2.5). |
| `WFB.lean`, `WF.lean` | `wfB`, `wf_static` | `List.range 4`, `< 4` | **Verbatim** | `wfB NU q cq F` checks `List.range NU`. |
| `Cell43/Pat.lean` | `REPS`, `S4`, `pat`, `Fof6`, `pattern_rep` | Hard-coded `4`, `C(4,2) = 6` bits, 11 `REPS`, 24 `S4` | **Scaling change** | See §2.5: `NU=3` has 4 `REPS`, 6 `S3`, 8 patterns (trivial `Pat3`); `NU=5,6` skip `REPS`/`pat` completely and use sorted-$n$ decision trees + concrete `Hyp.relabelU` at leaves! |
| `Cell43/Setup.lean` | `acct`, `HypJ.relabelU`, `HypJ.relabel`, `HypJ.setQ`, `HypJ.restrict` | `4`, `6 - F.length` (`C(4,2)`), 4-term `nC` sum | **Verbatim** | General `acct NU`: `C.card ≤ (NU.choose 2 - F.length) + (∑ x ∈ Finset.range NU, nC NU H uu x) + E`, yielding `need = 43 - NU.choose 2 + F.length - E` (`NU=3: 40+|F|-E`, `4: 37+|F|-E`, `5: 33+|F|-E`, `6: 28+|F|-E`). |
| `Cell43/BadQ.lean` | `BadQ`, `HypJ.qh_sum`, `CoreA`, `Surv7`, `close7_of` | `4 * A`, `r < 11`, `37 + |F| - E`, `7` | **Verbatim** (with `NU * A`) | `HypJ.qh_sum : need ≤ NU * A` (from `∑_{x < NU} nC x ≤ NU * A`); `CoreA NU A q c` checks `NU * A < need`. |

---

### 1.3 Deep Dive on the Five Subtle / Non-Verbatim Mathematical Points

#### 1.3.1 `capU` and `NO_cap` (Exact Formula and Induction)
For any $v < \mathrm{NU}$, vertex `uu v` has exactly `NU - 1 - dF F v` neighbours inside `Uset NU uu` (by `gU`, `uinj`, and `Fdeg`), and $\deg_G(\mathrm{uu}\,v) \le 9$, so:
$$|\mathrm{NO}(v)| = |N_G(\mathrm{uu}\,v) \setminus U| \le 9 - (\mathrm{NU} - 1 - d_F(F, v)) =: \mathrm{capU}(\mathrm{NU}, F, v).$$
Since $d_F(F, v) \le \mathrm{NU} - 1$, there is no Nat underflow in `NU - 1 - dF F v`, and for $\mathrm{NU} \le 10$ we also have $\mathrm{NU} - 1 - d_F(F,v) \le 9$.
To eliminate the 4-way `rcases` in `World.lean:146-148`, we use:
```lean
theorem range_filter_ne_len : ∀ (n v : Nat), v < n → ((List.range n).filter fun w => w != v).length = n - 1
```
proved in 6 lines by induction on `n` using `List.range_succ` (`List.filter_append`).

#### 1.3.2 Connector Bounds `cSL` and Triple Pigeonhole `rB`
- **`XS_sl`**: For $x, y < \mathrm{NU}$, $x \ne y$, `(x, y) ∈ F`, `sl` (from `K4D10M`) uses only `C.neighborFinset (uu x) \ Uset` and `C.neighborFinset (uu y) \ Uset` having size $\ge m_x, m_y$ and $\neg G.\mathrm{Adj}(\mathrm{uu}\,x, \mathrm{uu}\,y)$. Completely `NU`-independent: $|\mathrm{XS}(x, y)| \ge \min(m_x, m_y) - 2$.
- **`XS_rB` (triple pigeonhole)**: For any $x \ne y < \mathrm{NU}$ and any $v < \mathrm{NU}$ with $v \ne x, v \ne y$, $(x, v) \in F$, $(y, v) \in F$:
  $$\mathrm{XS}(x, v) \cup \mathrm{XS}(y, v) \subseteq \mathrm{NO}(v) \quad\text{and}\quad \mathrm{XS}(x, v) \cap \mathrm{XS}(y, v) \subseteq \mathrm{XS}(x, y),$$
  so $|\mathrm{XS}(x, y)| \ge c_{\mathrm{SL}}(x, v) + c_{\mathrm{SL}}(y, v) - \mathrm{capU}(\mathrm{NU}, F, v)$.
  - **Valid verbatim for every `NU`**! At `NU = 3`, there is at most 1 choice of $v$; at `NU = 5, 6`, there are up to 3–4 choices of $v$, and $\mathrm{capU}$ is smaller (`5 + dF`, `4 + dF`), making `rB` significantly stronger.
  - **Crucial detail**: `XS_rB` holds even when $(x, y) \notin F$ (a direct $G[U]$-edge)! This is already true in `K4D9P/World.lean:169`, and at `NU = 5, 6` using `rB` on $G[U]$-edges closes roughly half of the remaining $E = 7$ `(5,2)` vectors (see §3.3).

#### 1.3.3 U-Paths (`upTab`), R1/R2/R3 Bitmasks, and R6 Conflicts
- **U-path lengths**: A U-skeleton `(sq, st)` of $L = |\mathrm{sq}| \ge 1$ distinct U-vertices and $nc = |\mathrm{st.filter\ id}|$ outside connectors has total vertex count $k = L + nc$. To close a $C_8$ with a Q-path (R1: $j \in 1..7$, $k = 8 - j$), a W-vertex + Q-path (R2: $j \in 1..6$, $k = 7 - j$), or two W-vertices + Q-path (R3: $j \in 1..5$, $k = 6 - j$), we need $1 \le k \le 7$, hence $1 \le L \le \min(\mathrm{NU}, 7)$.
  - At `NU = 3`: max $L = 3$, max $nc = 2$, so max $k = 5$ (no $k \in \{6, 7\}$ paths exist; `up[u][v][6] = up[u][v][7] = 0`, all soundness proofs still hold vacuously).
  - At `NU = 5`: $L = 5$ paths arise ($nc = 0,1,2 \Rightarrow k = 5,6,7$).
  - At `NU = 6`: $L = 6$ paths arise ($nc = 0,1 \Rightarrow k = 6,7$, e.g., $k = 6$ with 0 connectors fires in R2 at $j = 1$, and $k = 7$ with 1 connector fires in R1 at $j = 1$).
- **Endpoint coincidence checks (`u != v || j == 7`, `j == 6`, `j == 5`)**: Since `sq` is nodup, `sq.head = sq.last` iff $L = 1$ iff $nc = 0$ iff $k = 1$, which occurs iff $j = 7$ (R1), $j = 6$ (R2), or $j = 5$ (R3). Thus the `u != v || j == ...` guards in `mkCtx` remain **100% verbatim valid for all `NU`**!
- **R6 (`R6B`, `R6`)**: `selfOK` checks two vertex-disjoint Q-paths $P_1, P_2$ of total length 6 with all four endpoints in $S \subseteq Q$. Neither `selfOK_c8` nor the fibre-counting proof `r6_true` depends on `NU` except for replacing `popc 4` → `popc NU`, `List.range 4` → `List.range NU`, and `List.range 16` → `List.range (2 ^ NU)`. However, **R6 is not required for any of the four cells** (`0` OPEN under R1–R5 across all jobs).

#### 1.3.4 U-Only $C_8$ (`UCyc.lean`) — Genuine Mathematical Generalization
In `K4D9P/UCyc.lean`, `closesU` only tested $L = 4$ with 4 connectors (`cycPairs` of length 4). For general `NU`, a U-only $C_8$ consists of a cyclic sequence $o = [x_0, \dots, x_{L-1}]$ of $L$ distinct vertices in $\{0, \dots, \mathrm{NU}-1\}$ and step flags $\mathrm{st} : \mathrm{List\ Bool}$ of length $L$ (`false` = direct $G[U]$-edge, `true` = outside connector) satisfying:
$$4 \le L \le \min(\mathrm{NU}, 8), \qquad nc = \#\{i : \mathrm{st}_i = \mathrm{true}\} = 8 - L.$$
- **`NU = 3`**: No $L$ satisfies $4 \le L \le 3$; **no U-only $C_8$ exists** (`closesU` is vacuous).
- **`NU = 4`**: Only $L = 4, nc = 4$ (all 4 steps connectors).
- **`NU = 5`**: Both $L = 4, nc = 4$ (0 direct edges) and $L = 5, nc = 3$ (2 direct $G[U]$-edges).
- **`NU = 6`**: $L = 4, nc = 4$; $L = 5, nc = 3$; AND $L = 6, nc = 2$ (4 direct $G[U]$-edges).

Rather than hard-coding `uOrders` (which would have `6 + 12 + 60 = 78` cycles and `10–15` step patterns at `NU = 6`), we make `UCyc` **witness-checked** in Core Lean:
```lean
def cycStepPairs (o : List Nat) (st : List Bool) : List ((Nat × Nat) × Bool) :=
  (o.zip (o.tail ++ [o.headD 0])).zip st

def uCycWitOK (NU : Nat) (F : List (Nat × Nat)) (m : List Nat) (o : List Nat) (st : List Bool) : Bool :=
  decide (4 ≤ o.length) && decide (o.length ≤ 8) && decide (st.length == o.length) &&
  decide o.Nodup && o.all (fun x => decide (x < NU)) &&
  let ps := cycStepPairs o st
  decide (o.length + (ps.filter (·.2)).length == 8) &&
  !(ps.any fun p => !p.2 && isF F p.1.1 p.1.2) &&
  decide (1 ≤ slack1 (sortN ((ps.filter (·.2)).map fun p => rB NU F m p.1.1 p.1.2)))
```
Soundness `uCycWitOK_sound (H : HypU NU G C uu F m) (v0 : V) (h : uCycWitOK NU F m o st = true) : False` uses `UPathG.greedy` on `ps.filter (·.2)` (distinct unordered/ordered pairs because $L \ge 4$ and `o.Nodup` prevents $(x, y) = (y, x)$ or repeated directed arcs!) plus `UPathG.expand_*` on the open chain `o` and the closing wrap step `(o.last, o.head)` (either a direct edge or one last connector `c (o.last, o.head)`), feeding straight into `UPathG.c8_of_vchain` (~45 lines, works for every $L \in 4..8$ simultaneously!).

#### 1.3.5 `K4PCap` (Erratum E4) — New U-Only Closer for `NU ≥ 5`
At $\Delta = 10$, `K4D10M.K4P` used `Ry + Rz > deg(v)` (full degree) in `K4P'`. At $\Delta = 9$, Erratum E4 showed that the 2-set bound against full degree fails to eliminate $E = 4$ in `(5,2)` and $E = 1$ in `(6,1)`, whereas bounding inside `NO NU G uu v` of size $\le \mathrm{capU}(\mathrm{NU}, F, v)$ succeeds completely.

Exact corrected statements in `K4D9U.K4PCap` (on `HypU NU G C uu F m`, valid for any `NU ≥ 5`):
- **Theorem `k4p_cap` (4-set cap)**: Let $k_0, k_1, k_2, k_3, v < \mathrm{NU}$ be five distinct indices such that $G[\{k_0,k_1,k_2,k_3\}] = K_4$ (`isF F k_i k_j = false` for $i \ne j$). Writing $r_i := \mathrm{rB}(\mathrm{NU}, F, m, v, k_i)$, if
  $$(\forall i < 4,\; 3 \le r_i) \;\wedge\; r_0 + r_1 + r_2 + r_3 > \mathrm{capU}(\mathrm{NU}, F, v),$$
  then `False`.
  *Proof*: Each $R_i := \mathrm{XS}(\mathrm{NU}, G, \mathrm{uu}, v, k_i) \subseteq \mathrm{NO}(\mathrm{NU}, G, \mathrm{uu}, v)$ satisfies $|R_i| \ge r_i \ge 3$ (by `XS_rB`). Since $\sum_{i=0}^3 |R_i| > \mathrm{capU}(\mathrm{NU}, F, v) \ge |\mathrm{NO}(v)|$ (by `NO_cap`), pigeonhole gives $i \ne j$ and $c \in R_i \cap R_j$. Pick $p \notin \{i, j\}$; pick $b \in R_j \setminus \{c\}$ ($|R_j| \ge 2$) and $a \in R_p \setminus \{b, c\}$ ($|R_p| \ge 3$), and let $q \in \{0,1,2,3\} \setminus \{i, j, p\}$. Then
  $$v - a - k_p - k_q - k_i - c - k_j - b - v$$
  is a $C_8$ in $G$ (vertices distinct since $a, b, c \notin U$ and $k_i, k_j, k_p, k_q, v$ distinct in $U$).
- **Theorem `k4p'_cap` (3-set cap)**: Let $k_0, x, y, z, v < \mathrm{NU}$ be five distinct indices such that $G[\{k_0, x, y, z\}] = K_4$ and $G.\mathrm{Adj}(\mathrm{uu}\,v, \mathrm{uu}\,k_0)$ (`isF F v k_0 = false`). Writing $r_w := \mathrm{rB}(\mathrm{NU}, F, m, v, w)$, if
  $$3 \le r_x \;\wedge\; 3 \le r_y \;\wedge\; 3 \le r_z \;\wedge\; r_x + r_y + r_z > \mathrm{capU}(\mathrm{NU}, F, v),$$
  then `False`.
  *Proof*: $R_x, R_y, R_z \subseteq \mathrm{NO}(v)$ satisfy $|R_x| + |R_y| + |R_z| > |\mathrm{NO}(v)|$, so two of them intersect; by complete symmetry of $\{x, y, z\}$ inside the $K_4$, WLOG $c \in R_y \cap R_z$. Pick $b \in R_z \setminus \{c\}$ ($|R_z| \ge 2$) and $a \in R_x \setminus \{b, c\}$ ($|R_x| \ge 3$). Then
  $$v - a - x - k_0 - y - c - z - b - v$$
  is a $C_8$ in $G$! (Note: `v ~ k_0` is not even needed for this cycle — wait: check the edges! `v-a` ($a \in R_x$), `a-x`, `x-k_0` (in $K_4$), `k_0-y` (in $K_4$), `y-c` ($c \in R_y$), `c-z` ($c \in R_z$), `z-b` ($b \in R_z$), `b-v` ($b \in R_z$). **Indeed `v ~ k_0` is NOT even used!** The 3-set condition $r_x, r_y, r_z \ge 3$ and $r_x + r_y + r_z > \mathrm{capU}(v)$ closes $C_8$ for **ANY** 3 vertices $\{x,y,z\}$ of a $K_4$ `{k0,x,y,z}` disjoint from $v$, regardless of whether $v \sim k_0$! This subsumes the 4-set case whenever any 3 of the 4 exceed $\mathrm{capU}(v)$, while the 4-set case additionally covers e.g. $3+3+3+3 = 12 > 9$ when no 3 sum exceeds 9.)
- *(Optional 2-set variant)*: If $3 \le r_x$, $2 \le r_z$, and $r_y + r_z > \mathrm{capU}(v)$, then $R_y \cap R_z \ne \emptyset$ directly gives the same $C_8$ (`v-a-x-k0-y-c-z-b-v`). Python verification (§3.3–§3.4) shows 4-set + 3-set `capU` already yields the exact same minimal orbit sets in `(5,2)` and `(6,1)` (and 0 survivors at $E = 4$ in `(5,2)` and $E = 1$ in `(6,1)`).
- **Important**: Notice `r_w := rB NU F m v w` works for **both** `cSL` (in plain `w5`/`w6` trees, since `cSL ≤ rB`) and full `rB` (in `ext5`/`ext6` trees), with zero duplication!

#### 1.3.6 Lemma `QH` Sum Bound (`BadQ.lean`)
In `K4D9P/Cell43/BadQ.lean:53`, `HypJ.qh_sum` sums `qh_bound` over `x = 0, 1, 2, 3` to get `need ≤ 4 * A`. For general `NU`:
```lean
theorem HypJ.qh_sum (H : HypJ NU G C uu e q cq F need) (hc : qhCert q cq pw Lf A = true) :
    need ≤ NU * A
```
proved in 5 lines by `Finset.sum_le_card_nsmul` over `Finset.range NU` (`nC NU C uu x ≤ A` for every `x < NU`).
- At `NU = 3`: `need ≤ 3 * A`. Since `need = 40 + |F| - E ≥ 40 - E`, any QH core with $3 A < 40 - E$ closes **all** `F`-patterns simultaneously! In particular:
  - For $E \in \{16, 17\}$ (cell `(3,3)` and `[3,1]`): $40 - E \ge 23$, so **every core with $A \le 7$** closes! All 5 canonical cores in `K4D9P.L43.Core.R0..R4` have $A \in \{3, 4, 5\}$, giving $3 A \le 15 < 23$ — **reusable verbatim**!
  - For $E \le 22$ (cell `(3,4)`): $40 - E \ge 18$, so every core with $A \le 5$ closes ($3 \cdot 5 = 15 < 18$). Even better, on a **sub-component** $Q_1 \subset Q$ (e.g. the 7v component in `[3,1]`), `qhCert` on $Q_1$ STILL bounds $n_C(u) \le A$ for the ENTIRE graph $C$ because `no_W` forbids ANY $C$-neighbour of `uu u` outside $U \cup Q_1$ — including inside $Q_2$!

---

## 2. Architecture Recommendation (`K4D9U`)

### 2.1 Parametrized `NU : Nat` vs. Per-NU Copies — Recommendation

We compare two designs:
- **Option A (Recommended): ONE parametrized namespace `K4D9U` with explicit `(NU : Nat)`** (keeping existing `K4D9P` untouched for `(4,3)` so none of the completed `(4,3)` build is invalidated).
- **Option B: Per-NU copies (`K4D9P3`, `K4D9P5`, `K4D9P6`)**, duplicating ~20 soundness/checker files three times.

**Recommendation: Option A (`K4D9U` with explicit `NU : Nat`).**

Why Option A strictly dominates Option B:
1. **Kernel reduction (`decide +kernel`) is identical when `NU` is an explicit `Nat`**: In `K4D9U`, every certificate module instantiates `NU` to a concrete numeral (`3`, `5`, or `6`), stored inside the concrete `Ctx` literal (`c.nu = 3`, `5`, or `6`). Lean 4 already evaluates `List.range q`, `popc q`, and `2 ^ q` inside `decide +kernel` in `K4D9P.CertX`, `K4D9B.QHN`, and `K4D9P.GoN` with zero overhead compared to hard-coded constants.
2. **Zero proof duplication (~60 files → ~21 files)**: Soundness (`World`, `UPathG`, `UPathS`, `R1`, `W`, `Count`, `Sound`, `QH`, `UCyc`, `K4PCap`, `Box`, `Aut`, `WF`, `TabSpec`, `PathSpec`, `UpSpec`, `Cert`, `CertX`) is proved and reviewed **once** (roughly 2,200 lines total), eliminating copy-paste drift bugs of the exact kind seen in L3-B1 / L2-M1.
3. **`K4D9P` stays frozen**: Cell `(4,3)` is already built and verified on `K4D9P`. `K4D9U` can even share `K4D9P.UPathG`, `K4D9P.QHSplit`, `K4D9P.QDefs`, `K4D9P.QTree`, `K4D9P.GoN`, and `K4D9P.Cell43.Count` directly via imports, avoiding any re-proving of `NU`-independent graph lemmas.
4. **No R6 needed in `K4D9U`**: Across all 4 target cells (`693 + 1` orbit jobs), R1–R5 close 100% (`0` OPEN). If an unexpected vector ever needed R6 later, `R6B`/`R6` generalize cleanly by `4 → NU`, `16 → 2 ^ NU` as optional add-on modules.

---

### 2.2 Critical Kernel Redesign: Witness-Checked `pt` and `up` Tables

In `K4D9P`, constructing `c = mkCtx q cq F m` proved `ptab q cq = ptLit` (row by row via DFS `prow`) and `upTab F m = upLit` (via exhaustive `upEntries`). At `NU = 5, 6` and `q = 9, 10`, both exhaustive computations hit severe walls:
- **Exhaustive `upEntries` explodes at `NU = 6`**: `seqs` generates $\sum_{L=1}^6 \frac{6!}{(6-L)!} = 1{,}956$ vertex sequences; paired with $2^{L-1}$ step masks this yields **`37,986` `(sq, st)` pairs**, which `upTab` folds across $6 \times 6 \times 9 = 324$ cells (> 12M kernel comparisons!). Even at `NU = 5`, `upEntries` has `3,385` pairs folded across `225` cells.
- **DFS `pathEx` (`prow`) explodes on dense `q = 9, 10` graphs in `(3,4)`**: With `278` surviving `Q`'s (mostly 9v with `e = 18..22` edges), row-by-row `prow` would require `278 × 9 ≈ 2,500` `PtR` modules and risks kernel timeouts on 7-step DFS in 22-edge 9v graphs.

**Key Mathematical Observation (One-Sided Monotonicity)**:
In `mkCtxT NU q cq F m pt up`, **both `pt` and `up` are used strictly positively**:
- `r1forb`, `r2bad`, `h7`, and `conf` only require:
  1. `get3 pt a b j = true → ∃ C[Q]\text{-path of } j \text{ vertices from } a \text{ to } b` (`pt_sound`);
  2. `getN3 up v u k ≥ s + 1 → Nonempty (USkel NU F m v u k s)` (`up_sound`).
- Soundness **NEVER** requires `pt` or `up` to be maximal/complete (omitting a true entry only makes the checker weaker, never unsound)!

**Redesigned Core Witness Checkers (`K4D9U.CtxT`)**:
1. **Path table witness `ptWitOK (q : Nat) (cq : List (Nat × Nat)) (pw : List (List Nat)) (pt : List (List (List Bool))) : Bool`**:
   - `pw` supplies one explicit vertex-list path $P = [v_0, \dots, v_{j-1}]$ for each `true` entry `(a, b, j)` with $j \in 2..7$ (at most $q^2 \cdot 6$, and by symmetry $a < b$ only $\le \binom{10}{2} \cdot 6 = 270$ paths!).
   - `ptWitOK` checks: (i) every $P \in \mathrm{pw}$ is a valid nodup $C[Q]$-path of length $2..7$ in `< q`; (ii) every `true` entry `(a, b, j)` in `pt` has either `j == 1 && a == b` or a matching path in `pw` (or reversed path).
   - **Impact**: `Pt` drops from `~2,500` `PtR` DFS modules in `(3,4)` to **1 tiny Core module per $Q$** (`278` modules total, < 10 ms kernel `decide` each!), and `PathSpec` shrinks from 150 lines to ~35 lines!
2. **U-path table witness `upWitOK (NU : Nat) (F : List (Nat × Nat)) (m : List Nat) (uw : List (List Nat × List Bool)) (up : List (List (List Nat))) : Bool`**:
   - `uw` supplies one explicit skeleton `(sq, st)` for each nonzero cell `(u, v, k)` of `up` (at most $\mathrm{NU}^2 \cdot 7 \le 252$ skeletons, and typically only `20–80` nonzero entries!).
   - `upWitOK` checks: for every `u < NU, v < NU, k < 8`, if `s1 := getN3 up u v k > 0`, there is `(sq, st) ∈ uw` with `sq.headD 0 = u`, `sq.getLastD 0 = v`, `sq.Nodup`, `sq ⊆ range NU`, `st.length + 1 = sq.length`, `sq.length + #(true in st) = k`, no `false` step in `F`, and `s1 ≤ slack1 (sortN (rB on true steps))`.
   - **Impact**: `Up` takes **1 tiny Core module per $(F, m)$** even at `NU = 6` (< 5 ms kernel `decide`!), and `UpSpec` shrinks from ~140 lines to ~45 lines!
3. **Direct `Ctx` theorem signature in `K4D9U.Sound`**:
   ```lean
   theorem not_hyp_of_certX {NU q : Nat} {cq F : List (Nat × Nat)} {m : List Nat}
       (hNU : 0 < NU) (c : Ctx) (pt : List (List (List Bool))) (up : List (List (List Nat)))
       (pw : List (List Nat)) (uw : List (List Nat × List Bool)) (ord : List Nat) (t : GX)
       (hpt : ptWitOK q cq pw pt = true) (hup : upWitOK NU F m uw up = true)
       (hc : mkCtxT NU q cq F m pt up = c) (ho : orderQ c = ord)
       (hnd : invB ord [] = true) (ht : chkX c ord [] t = true) :
       ¬ Hyp NU G C uu e q cq F m
   ```
   Notice that `mkCtx` / `ptab` / `upTab` / `upEntries` are **completely eliminated from the trusted certificate path**! Every `Ctx` module only proves `hpt`, `hup`, `hc`, `ho`, `hnd`, `wfB NU q cq F = true` by `decide +kernel` in Core Lean (zero Mathlib).

---

### 2.3 Full Module List for `K4D9U`

Every certificate leaf module (`Pt*`, `Up*`, `Ctx*`, `Part*`, `Comb*`, `Cls*`) imports **ONLY the Core Lean layer** (zero Mathlib imports), keeping build RAM around 200–450 MiB.

#### A. Core Lean Layer (`K4D9U` — zero Mathlib, 8 files)
1. `K4D9U/Check.lean`: `mem`, `popc`, `adjQ`, `isF`, `dF`, `capU NU`, `cSL`, `rB NU`, `sortN`, `slack1`, `get3`, `getN3`, `getL`, `getLL`, `Ctx` (with `nu : Nat`), `mkCtxT`, `lookup`, `Ctx.r1`, `Ctx.bmask`, `Ctx.coverOK`, `Ctx.hamfree`, `Ctx.adm`, `Ctx.compat`, `minL`, `Ctx.wcheck`, `Ctx.recL`, `orderQ`.
2. `K4D9U/Bits.lean`: `mem_iff_testBit`, `mem_maskOf`, `popc_eq`, `and_ne_zero`, `maskOf_lt`, `bmask_bit` (parametrized by `c.nu`).
3. `K4D9U/WitSpec.lean`: `walkB`, `walkOK`, `lastOf`, `ptWitOK`, `ptWitOK_sound`, `USkel NU`, `upWitOK`, `upWitOK_sound` (replaces `PathSpec` + `UpSpec` + `CtxT` in ~110 lines!).
4. `K4D9U/TabSpec.lean`: `r1forb_bit`, `r2bad_bit`, `h7_bit`, `conf_bit` for `mkCtxT NU q cq F m pt up` (general `NU`, `NU * u + v`).
5. `K4D9U/Cert.lean`: `cond`, `cntU`, `r2ok`, `wcheck_cap`, `wcheck_r2`, `adm_nil`, `recL_cons`.
6. `K4D9U/CertX.lean`: `covD`, `unc`, `DF`, `adm_DF`, `wD`, `wD_sound`, `invB`, `capAny`, `capAny_sound`, `r2Eok`, `r2Eok_sound`, `GX` (`.skip`, `.cap`, `.r2`, `.r2E`, `.fullD`, `.full`, `.node`), `chkX`, `chkX_sound`, `recL_consX`.
7. `K4D9U/WFB.lean`: `wfB NU q cq F` (static well-formedness, L-M1) + `uCycWitOK NU F m o st` + `k4pCapWitOK NU F m ...` (pure Bool witnesses for U-only closers so Core modules can decide them without Mathlib!).
8. `K4D9U/BoxB.lean`: `boxVecs (caps : List Nat) (need : Nat)` (arbitrary `NU`), `classOK`, `relabOK`, `isAut NU`, `permV NU` (Core Bool definitions for `NU = 3` box/orbit checking).

#### B. Mathlib Soundness Layer (`K4D9U` — Mathlib, 13 files)
9. `K4D9U/UPathS.lean`: `upath_G` for general `NU` (imports `K4D9P.UPathG` verbatim!).
10. `K4D9U/World.lean`: `Uset NU`, `HypU NU`, `Hyp NU`, `NO NU`, `XS NU`, `XS_sl`, `cSL_le`, `range_filter_ne_len`, `NO_cap`, `XS_rB`, `wf_static` (L-M1).
11. `K4D9U/R1.lean`: `lamN NU`, `lamN_lt`, `r1_ok`, `deg_ok`, `nbr_split`, `cnt_eq`, `nW_le`.
12. `K4D9U/W.lean`: `NWC NU`, `St`, `bmask_bad`, `adm_sub`, `compat_ok`.
13. `K4D9U/Count.lean`: `free_bound`, `wcheck_true`.
14. `K4D9U/Sound.lean`: `recL_true`, `not_hyp_of_recL`, `not_hyp_of_certX`.
15. `K4D9U/QH.lean`: `qh_bound`, `qh_closed` for general `NU` (reusing `K4D9P.QHSplit` / `qhCert`!).
16. `K4D9U/UCyc.lean`: `uCycWitOK_sound` (general $L \in 4..8$, via `UPathG.greedy` + `UPathG.expand_*` + `c8_of_vchain`).
17. `K4D9U/K4PCap.lean`: `k4p_cap` (4-set), `k4p'_cap` (3-set), `k4p2_cap` (2-set optional), `k4pCapWitOK_sound` (Erratum E4, on `HypU NU`).
18. `K4D9U/Box.lean`: inductive `dom_box` for `boxVecs`, `nC NU`, `HypJ NU`, `HypJ.toHyp`, `HypJ.ncap`, `HypJ.qh_sum` (`need ≤ NU * A`), `job_core`, `job_qh`, `job_bad`.
19. `K4D9U/Aut.lean`: `image_perm NU`, `Hyp.relabelU` (general bijection $U \to U$, supporting **both** $F \mapsto F'$ and $\mathrm{Aut}(F)$!), `HypJ.relabelU`, `HypJ.relabelQ`, `HypJ.setQ`, `HypJ.restrict`, `job_aut`, `job_aut_wit`.
20. `K4D9U/Setup.lean`: `acct NU` (`need = 43 - NU.choose 2 + |F| - E`), `label`, `gU_of`, `Fdeg_of` (generic over `NU`, importing `K4D9P.Cell43.Count` for `count_gen`/`wset_*`).
21. `K4D9U/BadQ.lean`: `BadQ NU`, `CoreA NU`, `Surv NU`, `closeQ_of` (generic bridge from `PQ` / `GoN` trees and `QH` cores).

*(Total framework: **21 small files**, ~2,200 LOC, built once and reused across `(3,4)`, `(5,2)`, `(6,1)`, and optionally `(3,3)`.)*

---

### 2.4 Memory Risk Analysis (Cap: 1000 MiB/module, ≤ 100 leaves/module)

We evaluate every potential memory hotspot against the 1000 MiB VmHWM cap and prior Δ = 9 / Δ = 10 empirical measurements (`K4D9P` Core `Part` modules: 220–450 MiB; `QT.E10.Root` with 730 flat Core imports: 329 MiB; `K4D10` `T94` Mathlib tree: 999 MiB):

| Risk area | Specific concern | Measured / structural bound | Concrete mitigation |
|---|---|---|---|
| **1. `Ctx.adm` on $q = 9, 10$ (`(3,4)`)** | `List.range (2 ^ q)` has 512–1024 masks per leaf (Erratum E6) | Python sweep across all 693 jobs: **`0` `full_only` leaves** (`100%` close via `.fullD` = `wD`/`covD`) | Emit `.fullD` exclusively; **never emit `.full`** in any certificate. Worst `DF` cover-DFS at $q=9,10$ has $\le 15$ minimal covers (verified in Gate 0C at < 400 MiB). |
| **2. `upTab` at `NU = 6` (`(6,1)`)** | Exhaustive `upEntries` has 37,986 entries → OOM/timeout | Replaced by `upWitOK` over $\le 252$ explicit skeletons (`≤ 60` nonzero in practice) | Witness-checked `Up` module (Core Lean, < 260 MiB, < 0.1 s). |
| **3. `ptab` on dense 9v `Q` (`(3,4)`)** | DFS `prow` slow on 22-edge 9v graphs; ~2,500 `PtR` modules | Replaced by `ptWitOK` over $\le 216$ explicit vertex lists | Witness-checked `Pt` module (1 Core module per $Q$, < 260 MiB). |
| **4. Branch width $2^{\mathrm{NU}} = 64$ at `NU = 6` (`(6,1)`)** | `.node ch` has 64 children instead of 16 (`List.range 64`) | Only 16 `(6,1)` jobs, `q = 3` ($P_3$ or $K_3$!), tree depth $\le 3$! `max_lv = 1,984`, mean `321` lv | Split every `Part` module to **≤ 80 leaves** (cap ≤ 100); at depth $\le 3$ with `q = 3`, each `Part` has tiny `Ctx` (`q = 3`, `r1forb` is $3 \times 3$!) and compiles in < 350 MiB. In `Comb` (`recL_consX`), split 64-way `la < 64` into two/four balanced binary chunks (`la < 32` / `32 ≤ la`) or a 64-arm `match` (well under the 60-arm Mathlib limit; Core Lean handles 64 arms at ~300 MiB). |
| **5. `Part` leaf density (`(3,4)` `[3,1]` max `4,171` lv, `9v` max `1,476` lv)** | Large `GX` literal terms inflate kernel reduction RAM | Standard `emitX` chunking at **≤ 80 leaves/Part** (≤ 100 hard cap) | Same split-above-cut `recL_consX` architecture as `K4D9P`, Core Lean only (< 450 MiB/Part). |
| **6. Mathlib `import` fan-in on dispatchers (`(3,4)` has 278 $Q$'s, 567 jobs)** | Flat Mathlib file importing 567 job modules hits > 1000 MiB (`L2-M1`, `E5`) | Flat Core imports are cheap (`QT.E10.Root`: 730 imports = 329 MiB), but Mathlib imports accumulate olean RAM | **Private-import firewalls** (`import` not `public import` inside `Comb`/`Close` files, exposing only the single `¬ Hyp` / `BadQ` theorem) + **two-level dispatchers with ≤ 40 arms per Mathlib file** (strictly under E5's ≤ 60-arm ceiling). |
| **7. `w5`/`w6` Mathlib decision trees (`(5,2)`, `(6,1)`)** | `K4D10` `T94` reached 999 MiB on a deep Mathlib decision tree (E8) | Split every `w5`/`w6` tree into sub-trees of **≤ 50 leaves/module** (strictly under E8's ≤ 60-leaf cap) | Reuse `K4D9V`/`K4D9X` splitter pattern (`K4D9X` already compiled cleanly for `(6,0)`!). |
| **8. Static `wfB` & `#audit_axioms` gates** | Prevent vacuous `¬ Hyp` (L-M1) or stray axioms (L2-m4) | 1 `decide` per `Ctx` (`wfB NU q cq F = true`) + `#audit_axioms K4D9U ...` | Built into emitter templates from day 1. |

---

### 2.5 `REPS` (Atlas Graphs on `NU` Vertices) and `S_NU` Relabelling Generation

A critical finding of this design is that **`REPS` + `S_NU` + `boxVecs` does NOT scale uniformly across `NU = 3, 5, 6`**. Quantifying the exact combinatorics:

| `NU` | Non-iso graphs (`|REPS_NU|`) | `|S_NU|` | Raw edge patterns $2^{\binom{\mathrm{NU}}{2}}$ | Max `boxVecs` (single $F$) | Total `boxVecs` across all `REPS` (at max $E$) | Best strategy |
|---:|---:|---:|---:|---:|---:|---|
| **3** | **4** | **6** | **8** | **28** | **74** (at $E=22$) | **`Pat3` (`REPS_3` + `S_3` + `boxVecs`)** — 1 tiny Core module! |
| **4** *(existing)* | 11 | 24 | 64 | 256 | 1,648 (at $E=17$) | `Cell43.Pat` (`REPS_4` + `S_4` + `boxVecs`) |
| **5** | **34** | **120** | **1,024** | **715** | **8,064** (at $E=7$) | **Sorted-$n$ `w5` decision tree + `K4PCap`/`rB` + leaf `relabelU`** (only **38–47** leaves!) |
| **6** | **156** | **720** | **32,768** | **10,872** | **353,287** (at $E=3$) | **Sorted-$n$ `w6` decision tree + `K4PCap`/`rB` + leaf `relabelU`** (only **18–19** leaves!) |

#### Detailed Strategy by `NU`

1. **`NU = 3` (`(3,3)` and `(3,4)`) — Direct `Pat3` (`REPS_3`, `S_3`, `boxVecs`)**:
   - `REPS_3` has 4 graphs on `{0, 1, 2}`: `[]` ($K_3$), `[(0,1)]` ($K_3 - e$), `[(0,1),(0,2)]` ($P_3$), `[(0,1),(0,2),(1,2)]` ($\overline{K_3}$).
   - `S_3` has 6 permutations; `pat3` has $2^3 = 8$ masks. `pattern_rep3` checks all 8 patterns against `REPS_3 × S_3` in **one `decide` (< 1 ms)**.
   - Even at the worst $E = 22$, total `boxVecs` across all 4 `REPS_3` is only **74** (max 28 for a single $F$), collapsing to **31** `Aut(F)`-orbits!
   - Since `closesU 3` is vacuous, `classOrbOK3` (`R = boxVecs` mod `Aut(F)` via `S_3` — just 6 perms!) runs in **1 tiny Core module** for all $E \in 16..22$.
   - Note: `Q`-shape completeness (for `8v`, `9v`, `[3,1]`, `[2,2]`) is completely independent of $r < 4$, so `BadQ 3 q cq E` quantifies over `r < 4` identically to `K4D9P.Cell43.BadQ`.

2. **`NU = 5` (`(5,2)`) and `NU = 6` (`(6,1)`) — Sorted-$n$ Decision Trees + Leaf `Hyp.relabelU` (NO `REPS_5/6`, NO `S_5/6`, NO `boxVecs`!)**:
   - Why **NOT** `REPS_5`/`REPS_6` + `boxVecs`: At `NU = 6`, classifying $2^{15} = 32{,}768$ patterns into 156 `REPS_6` and checking `353,287` box vectors against `720` permutations + `uCycWitOK` + `k4pCapWitOK` would bloat the build by **~500–1,000 unnecessary `Cls` modules** and risk hitting kernel limits on `boxVecs` of size `10,872`.
   - **What works cleanly (already proven in `K4D9V` for `(5,1)` and `K4D9X` for `(6,0)`)**:
     1. Sort the `NU` vertices of $U$ by nonincreasing exterior $C$-degree: $n_0 \ge n_1 \ge \dots \ge n_{\mathrm{NU}-1}$ (already in `K4D9V.Graph` / `K4D9X.Graph`, 15 lines using `List.mergeSort` / `Fin.sort`).
     2. Run a `K4D9V.Var`/`K4D9X.Defs`-style branch-and-bound decision tree (`w5_52` / `w6_61`), branching on adjacency bits $G.\mathrm{Adj}(u_i, u_j)$ and integer thresholds on $n_i$, with leaves closed by:
        - degree-sum accounting ($\sum n_i < \mathrm{need}$),
        - U-only $C_8$ via `uCycWitOK` (supporting both `cSL` and `rB` on all pairs, including $G[U]$-edges),
        - `K4PCap` (`k4p_cap` / `k4p'_cap`, Erratum E4),
        - and for `(5,2)` $E \in \{8, 9, 10\}$: `K4D10M.LQ.lemmaQ` verbatim (Erratum E7, **0** residual leaves!).
     3. At each of the tiny number of **surviving leaves** (verified in Python, §3.3–§3.4):
        - **`(6,1)`**: only **1** leaf at $E = 2$ and **18** leaves at $E = 3$ (all-sum; `17` exact-sum) → **19** leaves total!
        - **`(5,2)`**: only **1** leaf at $E = 5$, **8** leaves at $E = 6$, and **38** leaves at $E = 7$ (all-sum; `30` exact-sum) → **47** leaves total!
     4. Each surviving leaf holds a concrete labelled `(F_leaf, m_leaf)` with $m_{\text{leaf}, x} \le n_x$ and dispatches via **ONE concrete permutation `p : List Nat`** (`Hyp.relabelU` checked by `decide` on `NU` entries!) directly to the canonical `K4D9U` orbit theorem `¬ Hyp NU G C uu' e q cq F_canon m_canon`!
   - **Result**: Zero `REPS_5`, zero `REPS_6`, zero `S_5`/`S_6` enumeration, zero `boxVecs` modules — just ~4–8 small decision-tree modules (≤ 50 leaves each) directly bridging `(G, C, U)` to the **16** orbit jobs of `(6,1)` and **110** orbit jobs of `(5,2)`!

---

## 3. Per-Cell Bridges from `(G, C, U)` to `K4D9U`

In all four cells we work under `K4D9F.frame9` (`|C| ≥ 43` by contradiction, giving `hsp : ∀ K, |K| = 7 → |inK C K| ≤ 17` via `K4D9F.k7c_dense9`, and `E := |{e ∈ C : e ∩ U = ∅}| ≤ hD T` via `ext_le`).
From `K4D9U.Setup.acct NU`:
$$43 \le |C| \le \left(\binom{\mathrm{NU}}{2} - |F|\right) + \sum_{x < \mathrm{NU}} n_C(x) + E \implies \mathrm{need}(\mathrm{NU}, F, E) = 43 - \binom{\mathrm{NU}}{2} + |F| - E.$$

### 3.1 Cell `(3,3)` — `NU = 3`, $T = 3$ *(Summary; full deep dive in §4)*
- **Accounting**: `need = 40 + |F| - E`, with $|F| \le 3$.
- **Lower bound $E \ge 16$**: $\sum_{x < 3} \mathrm{capU}(3, F, x) = 21 + 2|F| \le 24 + |F| < 25 + |F| \le 40 + |F| - E$ for every $E \le 15$ (`omega`, **0 modules**).
- **Upper bound $E \le 17$**: `K4D9F.frame9` gives $E \le \mathrm{hD}(3) = 17$ (and $E \ge 18$ directly hits `K4D9F.k7c_dense9`).
- **Component shape**: Among partitions of $T = 3 = \sum \lfloor |V_c|/2 \rfloor$, `[1,1,1]` has $\le 3 \cdot 3 = 9 < 16$ edges, `[2,1]` has $\le 10 + 3 = 13 < 16$, and a 6-vertex component has $\le \binom{6}{2} = 15 < 16$. Hence $E \in \{16, 17\}$ forces a **single connected 7-vertex exterior component** (`|Wset| = 7`).
- **Closers & residuals**: As proved in §4, **30 of 31** graphs contain $C_7$ (`K4D9P.L43.Core.R0.cert`, $A = 3$, $3A = 9 < 23 \le \mathrm{need}$), and the **sole survivor** ($K_6 + \text{pendant}$ at $E = 16$) closes by a ~60-line hand lemma `k6_in_33`. **Residual `genU(3)` jobs: 0** (or 1 job / 59 leaves if done via `K4D9U`).

---

### 3.2 Cell `(3,4)` — `NU = 3`, $T = 4$

- **Accounting**: `need = 40 + |F| - E`.
- **Range of $E$**:
  - $E \le 15$: Closed by the same 3-line arithmetic contradiction ($\sum \mathrm{capU} = 21 + 2|F| < 40 + |F| - E$).
  - $E \ge 23$: Closed by `K4D9F.frame9` ($E \le \mathrm{hD}(4) = 22$).
  - Hence **$E \in \{16, 17, 18, 19, 20, 21, 22\}$**.
- **`u = 3` vector census (`Pat3` + `boxVecs` mod `S_3`)**:
  Across the 4 `REPS_3` graphs (`F` of size $0, 1, 2, 3$):
  | $E$ | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
  |---|---:|---:|---:|---:|---:|---:|---:|
  | Raw `boxVecs` | 1 | 4 | 10 | 20 | 34 | 52 | 74 |
  | `Aut(F)`-orbits | 1 | 2 | 5 | 10 | 15 | 22 | 31 |
  | Min $\max_u m_u$ (`Mreq`) | 9 | 9 | 8 | 7 | 7 | 7 | 6 |
  All 7 values of $E$ check in **1 tiny Core `Pat3` + `Cls3` module** (< 10 ms).

- **Exhaustive component partition of $T = 4$ (`comp34_9`, generalizing `K4D10Y.Cell34.comp34`)**:
  Every partition of $4 = \sum_c \lfloor |V_c|/2 \rfloor$ with $E \ge 16$ falls into one of five cases:
  1. **`[1,1,1,1]`**: max edges $4 \cdot 3 = 12 < 16$ — closed by `omega` (0 modules).
  2. **`[2,1,1]`**: max edges $10 + 3 + 3 = 16$, forcing the **unique** graph $K_5 + K_3 + K_3$ at $E = 16$ — closed in ~15 lines by `K4D10Y.Cell34`-style `SC-cut` between $K_5$ and one $K_3$ (two disjoint cross $G$-edges close a $C_8$ via a 5-path in $K_5$ and a 3-path in $K_3$).
  3. **`[2,2]`** (`5+5` or `5+4`, $E \in 16..20$, $e_1 \ge e_2 \ge 6$):
     - Total non-iso pairs: **24** (`20` closed by `SC-cut` between $Q_1$ and $Q_2$, **`4` survivors**: $2$ at $E=16$, $2$ at $E=17$).
     - **Q-completeness**: Degree-sorted 5v masks with $e \in 6..10$ (`15 + 10 + 4 + 1 + 1 = 31` masks!) and 4v mask with $e = 6$ (`1` mask: $K_4$) → **1 tiny Core `decide +kernel` module** classifies every `(5+5)` and `(5+4)` pair into either an explicit `SC-cut` path-pair witness or one of the 4 canonical survivors via `relabOK`!
     - **Residual `genU(3)`**: **5 orbit jobs** → **5/5 CLOSED**, **1,581 leaves** (`6` `.fullD`, `0` `full_only`, `max_lv = 399`).
  4. **`[3,1]`** (`7+3`, `7+2`, `6+3`, `6+2`, $E \in 16..20$, forcing $e_1 \ge 13$ and $e_2 \in \{1, 2, 3\}$):
     - Total non-iso pairs: **443** (`211` closed by `SC-cut`, `192` closed by `QH` on $Q_1$, **`40` survivors**).
     - **HUGE Q-completeness reuse**:
       - For 7v $Q_1$ with $e_1 \in \{13, 14, 15, 16, 17\}$: **REUSE `K4D9P.QT.E13..E17.Root` VERBATIM!** Every QH core in `QT.E13..E17` comes from `K4D9P.L43.Core.R0..R4.cert` with $A \le 5$. Because `no_W` on $Q_1 \subset Q$ forbids ANY $C$-neighbour of `uu u` outside $U \cup Q_1$ (even vertices in $Q_2$!), `HypJ.qh_sum` on $Q_1$ gives $\mathrm{need} \le 3 A \le 15 < 20 \le 40 - E$ (for all $E \le 20$)! Thus all `QT.E13..E17` cores close `[3,1]` **for free**, leaving only the `98 + 24 + 8 + 1 + 0 = 131` labelled 7v survivors of `QT.E13..E17` to pair with the 3 possible $Q_2$ shapes ($K_2, P_3, K_3$)!
       - For 6v $Q_1$ with $e_1 \in \{13, 14, 15\}$: degree-sorted 6v has only `4 + 1 + 1 = 6` masks (1 Core `decide` scan!).
       - Each `(Q_1, Q_2)` pair is then closed by an `SC-cut` witness (`K4D9B.SCCut` style), a `QH` cert on $Q_1$, or dispatched via `relabOK` to the 40 canonical survivors.
     - **Residual `genU(3)`**: **71 orbit jobs** → **71/71 CLOSED**, **18,899 leaves** (`3,418` `.fullD`, `0` `full_only`, `max_lv = 4,171`).
  5. **`[4]` — single 8v or 9v component**:
     - **`8v` ($E \in 16..19$; $E \ge 20$ closed verbatim by `K4D10Y.Q8.q8_false`)**:
       - `genc8d7 -D9 8 16:19`: **392** connected graphs → **374** closed by `QH` ($A \le 6$, $3A \le 18 < 21 \le 40 - E$), **`18` survivors**.
       - **Q-completeness**: `GoN` / `QTree`-style tree `Big34_8` on 8v ($e \in 16..19$, degree-sorted, with `.disc` leaf for any disconnected labelled survivor): **`5,561` leaves** (~129 Core modules at ≤ 50–80 lv/mod).
       - **Residual `genU(3)`**: **26 orbit jobs** → **26/26 CLOSED**, **1,706 leaves** (`26` `.fullD`, `0` `full_only`, `max_lv = 72`).
     - **`9v` ($E \in 16..22$)**:
       - `genc8d7 -D9 9 16:22`: **6,140** connected graphs → **5,924** closed by `QH` (using `A ≤ 5` for $E \le 22$: $3A \le 15 < 18 \le 40 - E$, and `A = 6` valid for $E \le 21$), **`216` survivors**.
       - **Q-completeness**: `GoN`-style tree `Big34_9` on 9v ($e \in 16..22$, degree-sorted, **including `.disc` leaf** per Erratum E8 for the 60 disconnected labelled survivors): **`60,267` leaves** (~1,189 Core modules).
       - **Residual `genU(3)`**: **465 orbit jobs** → **465/465 CLOSED**, **50,065 leaves** (`1,220` `.fullD`, `0` `full_only`, `max_lv = 1,476`).

- **Cell `(3,4)` `genU(3)` Grand Total**: **`278` Q-shapes, `567` orbit jobs, `72,251` leaves, `0` OPEN, `0` `full_only`** (100% `.fullD`).

---

### 3.3 Cell `(5,2)` — `NU = 5`, $T = 2$

- **Accounting**: `need = 43 - 10 + |F| - E = 33 + |F| - E`.
- **Range of $E$**: `K4D9F.frame9` gives $E \le \mathrm{hD}(2) = 10$. We split $E \in 0..10$ into four bands:
  1. **$E \le 3$**: `need ≥ 30 + |F|`. **ALREADY CLOSED verbatim** by the existing `K4D9V` tree (`K4D9V.Graph.cell51_9` only uses $E \le 3$ after `avoid_hD`, so extracting a 5-line helper `cell5_le3` reuses `K4D9V.T00` with **0 new modules**!).
  2. **$E = 4$**: Closed **completely** (`0` survivors!) by a `K4D9V`-style sorted-$n$ decision tree `w5_e4` using `uCycWitOK` + `K4PCap` (Erratum E4; Python verified `0` survivors even with plain `cSL` and 3-set `K4PCap`, no `rB` needed).
  3. **$E \in \{8, 9, 10\}$**: `K4D10V.Graph.comp52` (verbatim!) forces a single 5-set $Q \subseteq V \setminus U$ containing all $E \ge 8$ exterior $C$-edges. Per **Erratum E7**, **drop Lemmas Q3 and Q3′ completely**: Python verified that a plain sorted-$n$ `w5` tree augmented ONLY with `K4D10M.LQ.lemmaQ` verbatim (2-path rule + E7's $F$-edge rule via SL's common neighbour $a$ of $x, z$ when $n_x, n_z \ge 8$) closes **100% of $E \in \{8, 9, 10\}$ with `0` survivors** (neither `ext5` nor `K4PCap` is even needed for $E \ge 8$)!
  4. **$E \in \{5, 6, 7\}$** (the `genU(5)` band):
     - **Q-shape enumeration & completeness (18 shapes total)**:
       Since $T = 2$ and `Wset` has no isolated vertices, the only component partitions with $E \in \{5, 6, 7\}$ are:
       - `5v` single component ($|W| = 5$): **5** connected graphs at $E = 5$, **5** at $E = 6$, **4** at $E = 7$ (**14** shapes).
       - `4v` single component ($|W| = 4$): **1** at $E = 5$ ($K_4 - e$), **1** at $E = 6$ ($K_4$), **0** at $E = 7$ (`C(4,2) = 6 < 7`) (**2** shapes).
       - `[1,1]` = `3v + 3v` ($|W| = 6$): **1** at $E = 5$ ($K_3 + P_3$), **1** at $E = 6$ ($K_3 + K_3$), **0** at $E = 7$ (`3+3 = 6 < 7`) (**2** shapes; note `3v + 2v` has max $3+1 = 4 < 5$).
       - **Total Q-shapes**: $7$ at $E=5$, $7$ at $E=6$, $4$ at $E=7$ (**18 shapes total**).
       - **Completeness proof**: Degree-sorted 5v has only `21 + 14 + 10 = 45` masks at $e = 5, 6, 7$; 4v has `1 + 1 = 2` masks; `3+3` has `1 + 1 = 2` masks! **1 tiny Core `decide +kernel` module** maps every degree-sorted mask to its canonical `Q` representative via `relabOK`!
     - **Sorted-$n$ decision tree & residual `genU(5)` jobs**:
       | Tree closer variant | $E = 5$ leaves (orbits) | $E = 6$ leaves (orbits) | $E = 7$ leaves (orbits) | Total sorted-$n$ leaves (exact / all-sum) | `(Q, vec)` orbit jobs | Total `genU(5)` leaves | `.fullD` / `full_only` |
       |---|---:|---:|---:|---:|---:|---:|---:|
       | **`ext5(rB) + K4PCap` *(Recommended)*** | 1 (1) | 7–8 (5) | 30–38 (17) | **38** / **47** | **110** (`292` raw) | **15,067** | `358` / **`0`** |
       | `w5(cSL) + K4PCap` *(no `rB` in tree)* | 1 (1) | 8–9 (6) | 59–68 (30) | 68 / 78 | 169 | 28,100 | `1,270` / **`0`** |
       *(All 110/110 — and 169/169 — jobs CLOSE under R1–R5, `0` OPEN, `max_lv = 1,280`.)*
       Using `uCycWitOK` (which already uses `rB` on all pairs, including $G[U]$-edges!) + `k4pCapWitOK` inside the `w5` tree takes zero extra soundness machinery (both are already in `K4D9U`) and cuts the `(5,2)` `genU(5)` work nearly in half (**110 jobs, 15,067 leaves**, dispatching from just **38–47** tree leaves via single `Hyp.relabelU` calls!).

---

### 3.4 Cell `(6,1)` — `NU = 6`, $T = 1$

- **Accounting**: `need = 43 - 15 + |F| - E = 28 + |F| - E`.
- **Range of $E$**: `K4D9F.frame9` gives $E \le \mathrm{hD}(1) = 3$. We split $E \in \{0, 1, 2, 3\}$:
  1. **$E = 0$**: `need = 28 + |F|`. **ALREADY CLOSED verbatim** by the existing `K4D9X` tree (`K4D9X.Graph.cell60_9` only uses $E = 0$ after `avoid_hD`, **0 new modules**!).
  2. **$E = 1$**: Closed **completely** (`0` survivors!) by a `K4D9X`-style sorted-$n$ decision tree `w6_e1` using `uCycWitOK` + `K4PCap` (Erratum E4; Python verified `0` survivors even with plain `cSL` and 3-set `K4PCap`).
  3. **$E \in \{2, 3\}$** (the `genU(6)` band):
     - **Q-shape enumeration & completeness (2 shapes total — trivial!)**:
       Since $T = 1$ and $E \ge 2$, `Wset` is a **single connected 3-vertex component** (`|Wset| = 3`, since a 2-vertex component has at most 1 edge):
       - $E = 2 \implies Q \cong P_3$ (`[(0,1),(1,2)]`), unique up to relabelling!
       - $E = 3 \implies Q \cong K_3$ (`[(0,1),(0,2),(1,2)]`), unique!
       - **Completeness proof**: 3-line `decide` over the $2^3 = 8$ edge masks on 3 vertices!
     - **Sorted-$n$ decision tree & residual `genU(6)` jobs**:
       | Tree closer variant | $E = 2$ leaves (orbits) | $E = 3$ leaves (orbits) | Total sorted-$n$ leaves (exact / all-sum) | `(Q, vec)` orbit jobs | Total `genU(6)` leaves | `.fullD` / `full_only` |
       |---|---:|---:|---:|---:|---:|---:|
       | **`ext6(rB) + K4PCap` *(Recommended)*** | 1 (1) | 17–18 (15) | **18** / **19** | **16** (`26` raw) | **5,143** | `191` / **`0`** |
       | `w6(cSL) + K4PCap` *(no `rB` in tree)* | 2 (2) | 27–29 (21) | 29 / 31 | 23 | 9,399 | `639` / **`0`** |
       *(All 16/16 — and 23/23 — jobs CLOSE under R1–R5, `0` OPEN, `max_lv = 1,984`, `q = 3` throughout!)*
       The `w6_61` decision tree is split to **≤ 50 leaves/module** (strictly under E8's ≤ 60-leaf cap) and dispatches its **18–19** surviving leaves via concrete `Hyp.relabelU` directly to the **16** `K4D9U` orbit theorems!

---

## 4. Cell `(3,3)` Deep Dive — Recomputed Case List, `QH`, Sole Survivor, and Hand Proof

### 4.1 Recomputed Exact Case List (`genc8d7 -D9 7 16:17`)

As shown in §3.1, accounting (`need = 40 + |F| - E` vs. $\sum \mathrm{capU} = 21 + 2|F|$) and `K4D9F.frame9` (`hD 3 = 17`, `k7c_dense9`) force $E \in \{16, 17\}$ and a single connected 7-vertex exterior component $Q = C[W]$.

Running `genc8d7 -D9 7 16:17` (`/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7`) yields **31** non-isomorphic graphs (all 31 connected):
- **$e = 16$ (`21` graphs)**:
  - `20` graphs closed by `QH`: `16` with $A = 1$ ($|\mathrm{Lf}| = 8$), `3` with $A = 2$ ($|\mathrm{Lf}| = 9$: `FEv~w`, `FTnvw`, `F]znW`), and `1` with $A = 3$ ($|\mathrm{Lf}| = 12$: `FC~~w`, degs `(6,6,6,4,4,3,3)`).
  - **`1` survivor**: `#17` (`g6 = FTm~w`, degree sequence `(6, 5, 5, 5, 5, 5, 1)`, 21-bit mask `2097120`) = **$K_6$ plus a pendant edge** (`|Lf| = 66`, no `QH` certificate exists).
- **$e = 17$ (`10` graphs)**:
  - All **`10/10`** graphs closed by `QH`: `9` with $A = 1$ ($|\mathrm{Lf}| = 8$), `1` with $A = 2$ ($|\mathrm{Lf}| = 9$: `FTn~w`). **`0` survivors.**

#### Exact Graph & `QH` Certificate Summary Table
| $e(Q)$ | `genc8d7` graphs | Connected | `QH` closed ($A$ distribution) | Contains `R0` ($C_7$, $A=3$) | Survivors |
|---:|---:|---:|---|---:|---|
| 16 | 21 | 21 | 20 (`A=1`: 16, `A=2`: 3, `A=3`: 1) | **20 / 20** | **1**: `FTm~w` ($K_6 + \text{pendant}$, mask `2097120`) |
| 17 | 10 | 10 | 10 (`A=1`: 9, `A=2`: 1) | **10 / 10** | **0** |
| **Total** | **31** | **31** | **30** | **30 / 30** | **1** (`K_6 + \text{pendant}`) |

**Remarkable structural observation**: Every single one of the **30** `QH`-closed graphs contains the 7-cycle $C_7$, which is literally canonical core **`K4D9P.L43.Core.R0`** (`[(1,6),(0,6),(2,5),(0,5),(3,4),(1,4),(2,3)]`, mask `44336`, $A = 3$), whose `NU`-independent certificate
```lean
K4D9P.L43.Core.R0.cert : qhCert 7 [(1,6),(0,6),(2,5),(0,5),(3,4),(1,4),(2,3)] pw_cert lf_cert 3 = true
```
is **already compiled and verified** in `K4D9P`! Because $3 A = 9 < 23 \le 40 + |F| - E$, this **single** `QH` core suffices to close all 30 graphs simultaneously!

### 4.2 The Sole `genU(3)` Survivor and Its Short Hand Proof (`k6_in_33`)

For the sole survivor `FTm~w` ($K_6 + \text{pendant}$, $E = 16$), accounting forces $F = K_3$ (`|F| = 3`, $U$ independent) and $m = (9, 9, 9)$:
- **Via `genU(3)`**: Closes in `721` nodes / `270` leaves without early-R2, or **`87` nodes / `59` leaves** (`51 r2E + 7 r2 + 1 fullD`, `0 full_only`) with early-R2.
- **Short Hand Proof exists? YES!** A completely elementary ~60-line Lean proof (`k6_in_33`) closes this survivor directly — **letting cell `(3,3)` close completely with `QH` + ONE hand lemma, without `K4D9U` at all!**

#### Theorem `k6_in_33` (Complete Rigorous Proof)
> **Statement.** Let $G$ be $C_8$-free with $\Delta(G) \le 9$, $C \subseteq E(G)$ a strong clique with $|C| \ge 43$, $U = \{x, y, z\}$ ($|U| = 3$), $E = |\{e \in C : e \cap U = \emptyset\}| \le 16$, and suppose there is a 6-vertex set $K \subseteq V \setminus U$ such that $C[K] = K_6$. Then `False`.

**Proof (~60 lines in Lean, reusing only `K4D10M.sl` and `K4D10M.c8_list`):**
1. **Exact accounting forces $U$ independent and $n_u = 9$ for all $u \in U$.**
   For each $u \in U$, $n_u := |N_C(u) \setminus U| \le |N_G(u) \setminus U| = \deg_G(u) - \deg_{G[U]}(u) \le 9 - \deg_{G[U]}(u)$. Summing over $U$ gives $\sum_{u \in U} n_u \le 27 - 2 e(G[U])$. Since $|C \cap \binom{U}{2}| \le e(G[U])$ and $E \le 16$,
   $$43 \le |C| \le e(G[U]) + \sum_{u \in U} n_u + E \le e(G[U]) + (27 - 2 e(G[U])) + 16 = 43 - e(G[U]).$$
   Hence $e(G[U]) = 0$ (no $G$-edges inside $U$), $E = 16$, and $n_u = |N_C(u) \setminus U| = 9$ for every $u \in \{x, y, z\}$.
2. **Dichotomy on $K$ for every $u \in U$ and $w \in N_C(u) \setminus (U \cup K)$.**
   Write $N_K(v) := N_G(v) \cap K$. Fix $u \in U$ and any $w \in N_C(u) \setminus (U \cup K)$ (so $uw \in C$ and $u, w \notin K$).
   - By strong-cliqueness of $C$, every edge $ab \in C[K] = K_6$ has an endpoint in $N_G(u) \cup N_G(w)$, so $N_K(u) \cup N_K(w)$ is a vertex cover of $K_6$; hence $|N_K(u) \cup N_K(w)| \ge 5$.
   - If there existed distinct $a \in N_K(u)$ and $b \in N_K(w)$, ordering $K \setminus \{a, b\} = \{c_1, c_2, c_3, c_4\}$ would yield the $C_8$
     $$u - a - c_1 - c_2 - c_3 - c_4 - b - w - u$$
     in $G$ (all 8 vertices distinct since $u, w \notin K$, $u \ne w$, and $K \subseteq G$ is complete), contradicting $C_8$-freeness.
   - Since $|N_K(u) \cup N_K(w)| \ge 5 \ge 2$ and no distinct pair $(a, b) \in N_K(u) \times N_K(w)$ exists, either $N_K(u) = \emptyset \wedge |N_K(w)| \ge 5$, or $|N_K(u)| \ge 5 \wedge N_K(w) = \emptyset$.
3. **Double-counting rules out $N_K(u) = \emptyset$.**
   Suppose $N_K(u) = \emptyset$ for some $u \in U$. Then $N_C(u) \setminus (U \cup K) = N_C(u) \setminus U$ has cardinality $n_u = 9$, and by Step 2 every $w \in N_C(u) \setminus (U \cup K)$ has $|N_K(w)| \ge 5$, contributing at least $9 \times 5 = 45$ edges between $V \setminus K$ and $K$. However, every $a \in K$ has 5 neighbours inside $K$ ($K_6 \subseteq G$) and $\deg_G(a) \le 9$, hence at most $9 - 5 = 4$ neighbours in $V \setminus K$, for a total of at most $6 \times 4 = 24 < 45$ cross edges — contradiction.
   Therefore $|N_K(u)| \ge 5$ for **every** $u \in \{x, y, z\}$.
4. **Constructing a $C_8$ via `SL` on $y \not\sim_G z$.**
   Since $y \ne z$, $\neg G.\mathrm{Adj}(y, z)$ (Step 1), and $n_y = n_z = 9$, `K4D10M.sl` gives
   $$|\mathrm{XS}(y, z)| = |(N_G(y) \setminus U) \cap (N_G(z) \setminus U)| \ge \min(9, 9) - 2 = 7.$$
   Because $|K| = 6 < 7$, pick $w \in \mathrm{XS}(y, z) \setminus K$ (so $w \notin U \cup K$ and $y \sim_G w \sim_G z$).
   Inside the 6-set $K$, $|N_K(x)|, |N_K(y)|, |N_K(z)| \ge 5$ implies:
   - $|N_K(x) \cap N_K(z)| \ge 4 \ge 1$: pick $a_4 \in N_K(x) \cap N_K(z)$;
   - $|N_K(x) \setminus \{a_4\}| \ge 4 \ge 1$: pick $a_1 \in N_K(x) \setminus \{a_4\}$;
   - $|N_K(y) \setminus \{a_4, a_1\}| \ge 3 \ge 1$: pick $a_3 \in N_K(y) \setminus \{a_4, a_1\}$;
   - $|K \setminus \{a_4, a_1, a_3\}| = 3 \ge 1$: pick $a_2 \in K \setminus \{a_4, a_1, a_3\}$.
   Then
   $$x - a_1 - a_2 - a_3 - y - w - z - a_4 - x$$
   has 8 pairwise distinct vertices ($x, y, z \in U$; $w \notin U \cup K$; $a_1, a_2, a_3, a_4 \in K$ distinct) and all 8 edges in $G$, contradicting $C_8$-freeness. $\blacksquare$

### 4.3 Two Ultra-Short Closure Routes for Cell `(3,3)` (Both ZERO `K4D9U`)

- **Route A (Recommended — 1 standalone Mathlib file `K4D9F/Cell33.lean`, ~200 LOC, ZERO `QT` & ZERO `K4D9U`)**:
  1. Prove the 40-line 7-vertex Bondy–Chvátal / Ore lemma: every 7-vertex graph $H$ with $|E(H)| \ge 16$ either contains a Hamiltonian cycle $C_7$ or has a vertex of degree $\le 1$ (which forces $|E(H)| = 16$ and $K_6 \subseteq H$).
     *(Proof sketch: if $\delta(H) \ge 2$ and there is a non-edge $uv$ with $\deg(u)+\deg(v) \le 6$, then $|E(H)| = |E(H-\{u,v\})| + \deg(u) + \deg(v) \le 10 + 6 = 16$, forcing $H - \{u,v\} = K_5$ and $\deg(u)+\deg(v) = 6$ with $\deg(u), \deg(v) \ge 2$, which directly exhibits a $C_7$ in all three subcases $(|N(u)|,|N(v)|) \in \{(4,2),(3,3)\text{ with }N(u)=N(v),(3,3)\text{ with }N(u)\ne N(v)\}$; otherwise Ore's condition $\deg(u)+\deg(v) \ge 7$ holds for every non-edge, giving a $C_7$.)*
  2. If $C_7 \subseteq C[W]$: invoke `K4D9P.L43.Core.R0.cert` via a 15-line `qh_bound` wrapper for $u \in U$ → $n_u \le 3$ for all 3 vertices of $U$ → $|C| \le 3 + 9 + 17 = 29 < 43$.
  3. If $E = 16$ and $K_6 \subseteq C[W]$: invoke `k6_in_33`.
- **Route B (Alternative — 2 tiny glue files, ZERO hand Ore proof, ZERO `K4D9U`)**:
  Reuse the already-compiled `K4D9P.QT.E16.Root` + `K4D9P.QT.E17.Root` + `K4D9P.L43.Core.R0..R3.cert` (all cores have $A \le 5$, $3A \le 15 < 23$) and discharge the single listed survivor `2097120` via `k6_in_33`.

Either route closes cell `(3,3)` immediately with **1–2 Lean modules** and **zero** `K4D9U` certificates!

---

## 5. Ordered Build Plan & Module-Count Estimates

We order the build from **highest leverage / fastest verification** to **largest volume**, so every piece of `K4D9U` is stress-tested on small cells before committing to `(3,4)`:

### 5.1 Build Order

1. **Stage 0 — Cell `(3,3)` Standalone (`K4D9F/Cell33.lean`)**
   - Independent of `K4D9U`; closes `(3,3)` immediately via Route A (`Ore7` + `K4D9P.L43.Core.R0.cert` + `k6_in_33`, 1 module) or Route B (`QT.E16/17` + `k6_in_33`, 2 modules).
   - **Gate**: Compiles under `c.sh` (< 600 MiB VmHWM), `#audit_axioms` clean.

2. **Stage 1 — `K4D9U` Generic Layer (21 framework modules + 3 memory-stress tests)**
   - Build Core layer (8 files: `Check`, `Bits`, `WitSpec`, `TabSpec`, `Cert`, `CertX`, `WFB`, `BoxB`) and Mathlib layer (13 files: `UPathS`, `World`, `R1`, `W`, `Count`, `Sound`, `QH`, `UCyc`, `K4PCap`, `Box`, `Aut`, `Setup`, `BadQ`).
   - Build emitter suite (`k4d9/gen_u/`): `emit_pt.py` (witness `ptWitOK`), `emit_up.py` (witness `upWitOK`), `emit_ctx.py` (`mkCtxT` + `wfB` per L-M1), `emit_cert.py` (`Part`/`Comb` at ≤ 80 lv/mod, `.fullD`-only, L-M2 skip fix), `emit_wtree.py` (≤ 50 lv/mod `w5`/`w6` trees with `uCycWitOK` + `k4pCapWitOK` + leaf `relabelU`), `emit_big34.py` (`Big34_8` / `Big34_9` with `.disc` leaf per E8), and `emit_ax.py` (`#audit_axioms` per L2-m4).
   - **Gate 1 (Memory & Soundness Stress Test)**: Compile 3 worst-case synthetic modules before bulk generation:
     1. Worst `(6,1)` job (`NU = 6`, 64-way `.node`, 80 leaves) — require VmHWM ≤ 900 MiB;
     2. Worst `(3,4)` `[3,1]`/`9v` job (`NU = 3, q = 10`, 80 `.fullD` leaves) — require VmHWM ≤ 900 MiB;
     3. Worst `w6_61` 50-leaf Mathlib tree module — require VmHWM ≤ 900 MiB.

3. **Stage 2 — Cell `(6,1)` (`NU = 6, T = 1`)** *(smallest `K4D9U` cell — end-to-end test of `NU = 6`, `K4PCap`, witness `Up`, and sorted-$n$ leaf dispatch)*
   - Reuse `K4D9X` for $E = 0$; emit `w6_e1` ($E = 1$, 0 surv) and `w6_e23` ($E \in \{2,3\}$, 18–19 leaves); emit `2 Pt + 16 Up + 16 Ctx + ~75 Part + 16 Comb` Core modules and thin Mathlib wrappers + `Cell61` bridge.
   - **Gate 2**: `cell61_9 : C.card ≤ 42` compiles, all modules ≤ 900 MiB, `#audit_axioms` clean.

4. **Stage 3 — Cell `(5,2)` (`NU = 5, T = 2`)** *(medium `K4D9U` cell — validates 18-shape completeness and `Lemma Q` E7)*
   - Reuse `K4D9V` for $E \le 3$; emit `w5_e4` ($E = 4$, 0 surv), `w5_hi` ($E \in \{8,9,10\}$ with `K4D10M.LQ.lemmaQ` verbatim per E7, 0 surv), `w5_mid` ($E \in \{5,6,7\}$, 38–47 leaves), 1-module Q-completeness (`5v/4v/3+3`), and `18 Pt + 23 Up + 110 Ctx + ~250 Part + 110 Comb` Core modules + 18 per-$Q$ private-import Mathlib `BadQ` wrappers + `Cell52` bridge.
   - **Gate 3**: `cell52_9 : C.card ≤ 42` compiles, all modules ≤ 900 MiB, `#audit_axioms` clean.

5. **Stage 4 — Cell `(3,4)` (`NU = 3, T = 4`)** *(largest `K4D9U` cell)*
   - Sub-stage 4a: `Pat3` + `Cls3` (`REPS_3`, `S_3`, `boxVecs` for $E = 16..22$) + `[2,1,1]` hand `SC-cut` + `[2,2]` (`5` orbit jobs, `1,581` lv).
   - Sub-stage 4b: `[3,1]` (reusing `K4D9P.QT.E13..E17.Root` + 6v scan + `211 SC-cut` + `192 QH` + `71` orbit jobs, `18,899` lv).
   - Sub-stage 4c: `8v` ($E \ge 20$ via `K4D10Y.Q8.q8_false` + `Big34_8` `5,561` lv + `26` orbit jobs, `1,706` lv).
   - Sub-stage 4d: `9v` (`Big34_9` `60,267` lv with `.disc` leaf per E8 + `465` orbit jobs, `50,065` lv).
   - Sub-stage 4e: Two-level ≤ 40-arm Mathlib dispatchers + `Cell34` top-level bridge (`cell34_9 : C.card ≤ 42`).
   - **Gate 4**: `cell34_9` compiles, all modules ≤ 1000 MiB (target ≤ 900 MiB), `#audit_axioms` clean.

6. **Stage 5 — Final Axiom Audit & Top-Level Integration**
   - Run `#audit_axioms` over `K4D9U` and all four cell namespaces, confirming only `{propext, Classical.choice, Quot.sound}`, and plug `cell33_9`, `cell34_9`, `cell52_9`, `cell61_9` into `K4D9F.MainC`.

---

### 5.2 Bottom-Up Module-Count Estimates

| Stage / Component | Core Lean Modules | Mathlib Modules | Total Modules | Notes / Reuse |
|---|---:|---:|---:|---|
| **Stage 0: `(3,3)` standalone** | 0 | 1 | **1** | Route A (`Ore7` + `R0.cert` + `k6_in_33`); Route B: 2 mod |
| **Stage 1: `K4D9U` framework (+ smoke)** | 10 | 14 | **24** | 8 Core + 13 Mathlib + 3 Gate-1 stress modules |
| **Stage 2: `(6,1)` (`16` jobs, `5,143` lv)** | | | | Reuses `K4D9X` ($E=0$); witness `Pt`/`Up`; `ext6+K4PCap` |
| — `Pt` (2) + `Up` (16) + `Ctx` (16) + `Part` (75) + `Comb` (16) | 125 | — | 125 | Core Lean only (< 350 MiB each) |
| — Per-job wrappers + `w6` trees (≤ 50 lv) + `Cell61` | — | 28 | 28 | Private-import firewalls; ≤ 50 lv/tree mod |
| **Stage 3: `(5,2)` (`110` jobs, `15,067` lv)** | | | | Reuses `K4D9V` ($E\le 3$) & `K4D10M.LQ` ($E\ge 8$, E7) |
| — Q-complete (1) + `Pt` (18) + `Up` (23) + `Ctx` (110) + `Part` (250) + `Comb` (110) | 512 | — | 512 | Shared `Up` across `Q`s; Core Lean only |
| — Per-$Q$ `BadQ` wrappers (18) + `w5` trees (≤ 50 lv) + `Cell52` | — | 38 | 38 | Batched per $Q$ via private imports |
| **Stage 4: `(3,4)` (`278` $Q$'s, `567` jobs, `72,251` lv)** | | | | Reuses `QT.E13..17` (`[3,1]`) & `K4D10Y.Q8` ($8\text{v}, E\ge 20$) |
| — `Pat3`/`Cls3` (2) + `[2,2]`/`[3,1]` Q-complete (17) + `Big34_8` (130) + `Big34_9` (1,190) | 1,339 | — | 1,339 | `.disc` leaf in `Big34_{8,9}` (E8) |
| — `Pt` (278) + `Up` (31) + `Ctx` (567) + `Part` (1,200) + `Comb` (567) | 2,643 | — | 2,643 | Witness `Pt` saves ~2,200 `PtR` files! |
| — QH core/tree glue + per-$Q$ `BadQ` (278) + dispatchers (≤ 40 arms) + `Cell34` | — | 368 | 368 | Private-import firewalls; two-level dispatch |
| **Stage 5: Axiom Audits (`#audit_axioms`)** | 4 | 0 | **4** | Per L2-m4 |
| **GRAND TOTAL (all 4 cells)** | **4,633** | **449** | **5,082** | **91% Core Lean (220–450 MiB); 0 `full_only`; 0 R6** |

*(Sequential build wall-time estimate at ~3–4 s/Core module and ~10–15 s/Mathlib module: ~5–7 hours total — roughly 0.2 h for `(3,3)` + `K4D9U` + `(6,1)`, ~0.6 h for `(5,2)`, and ~4.5–6 h for `(3,4)`.)*

NU design: READY
