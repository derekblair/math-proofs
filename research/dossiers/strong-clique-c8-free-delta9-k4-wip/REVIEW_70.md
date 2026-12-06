# Neon Review — Cell `(7,0)` at $\Delta = 9$, Architecture B (`K4D9H7.*` + `K4D9F.F6`)

- **Scope**: Read-only review per `k4d9_lrev_scratch/NEON_BRIEF_70.md` (no `lean`/`lake` invoked; all independent Python verification run under `nice -n 19 timeout 600` + `ulimit -v 1500000`).
- **Overall verdict**: **SOUND** (0 soundness gaps; 0 proof-hygiene issues; minor non-blocking NITs noted at the end).

---

## 1. Witness Semantics (`WOK`, `wok_sound`, `K4D9A.Defs`, `K4D10W.Defs`) — **SOUND**

Checked every constructor of `Wt`, its `WOK` predicate (`K4D9H7/Chk.lean:39-79`), and its application in `wok_sound` (`Chk.lean:98-142`) line-by-line against `K4D10W.W70Closes` (`K4D10W/Defs.lean:24-29`) and `K4D9A.Cl9A` (`K4D9A/Defs.lean:19-75`):

- **`.cyc cl el`** (`Chk.lean:52-56, 100-105`) vs **`W70Closes`** (`K4D10W/Defs.lean:24-29`):
  - `nxt` (`Chk.lean:34`: `⟨(i.val + 1) % L, ...⟩`) is definitionally equal (by proof irrelevance) to `KGen.succMod` (`KGen/CycleInterp_Perm.lean:21-22`).
  - `WOK` requires `∃ h : 0 < cl.length`, `3 ≤ cl.length`, `cl.Nodup` (`List.nodup_iff_injective_get.mp hnd` gives `Function.Injective cl.get`), `(el.map (fm h)).Nodup`, `cl.length + (el.map (fm h)).length = 8`, `∀ i : Fin cl.length, i ∈ el.map (fm h) ↔ b (cl.get i) (cl.get (nxt i)) = 1`, and `∀ t, t.val + 3 ≤ m (cl.get ((el.map (fm h)).get t)) ∧ t.val + 3 ≤ m (cl.get (nxt ((el.map (fm h)).get t)))`.
  - `wok_sound` passes `eL := el.map (fm h)` into `hC` and lifts both lower bounds via `.trans (hm _)`. Note that `fm h` wrapping `e % L` is unconditionally sound because `WOK` verifies `Nodup`, `↔ b = 1`, and thresholds on the mapped list `el.map (fm h)` directly; moreover, our audit verified **0** out-of-range `el` entries across all 6,713 `.cyc` leaves.
- **All 8 `Cl9A` constructors** (`Chk.lean:57-76, 106-142`) vs **`K4D9A/Defs.lean:22-75`**:
  - `.k13p` (`K13PCl`), `.p3w` (`P3WCl`), `.p50` (`P50Cl`), `.p51e` (`P51eCl`), `.p51m` (`P51mCl`), `.p52` (`P52Cl`), `.p54` (`P54Cl`), `.p4e` (`P4ECl`) match the `K4D9A.Defs` hypotheses **literally field-for-field**, with every `n v` replaced by the lower bound `m v`.
  - In every clause, `n` occurs solely on the right-hand side of `≤` (note `capV b v` depends only on `b`, not `n`), so monotonicity `hm : ∀ i, m i ≤ n i` lifts every numeric bound soundly in `wok_sound` (including all 4 disjuncts of `4 ≤ m v1 ∨ 4 ≤ m v2 ∨ 4 ≤ m a1 ∨ 4 ≤ m a2` in `.p4e`).
- **Graph-side `Cl9A` (`K4D9A/{Close,Rules,Paths}.lean`)**:
  - Cross-checked `K4D9A.Close.cl9a_of` (`Close.lean:80-202`), `K4D9A/Rules.lean`, and `K4D9A/Paths.lean`: `cn_ge` applies `K4D10M.sl_cn`, `k13p`/`p3w` apply pigeonhole + explicit `c8_list`, and `p50`/`p51e`/`p51m`/`p52`/`p54`/`p4e` build `P5O`/`P4O` path oracles with the required slack (`s = 3` for `p5pair`/`p5p4pair`, `s = 2` for `p4edge`; `p54`'s two separate `Nodup` lists are sound because `p5p4pair` uses at most one of `hO5` or `hO4` in any branch).

---

## 2. Box Checker Semantics (`prop` / `infeas` / `split` / `abs_of_chk`) — **SOUND**

Inspected `K4D9H7/Chk.lean:21-32, 81-91, 145-225`:

- **`prop nd lo hi`** (`Chk.lean:31-32`) & **`prop_le`** (`Chk.lean:161-173`):
  - Computes `max (lo.getD i 0) (nd - (sum7 hi - hi.getD i 0))` for `i ∈ 0..6`.
  - `Nat` subtraction is safe: `hi.getD i 0 ≤ sum7 hi` always holds (exact inner subtraction), and if `nd ≤ sum7 hi - hi.getD i 0` then the outer subtraction truncates to `0 ≤ n i`; otherwise `nd - ∑_{j≠i} hi[j] ≤ ∑_j n j - ∑_{j≠i} n j = n i`. Proved cleanly by `fin_cases i <;> omega`.
- **`.infeas`** (`Chk.lean:87-88, 180-192`):
  - Checks `sum7 hi < nd` (contradicting `nd ≤ sn n ≤ sum7 hi`) or `∃ i : Fin 7, hi.getD i.val 0 < (prop nd lo hi).getD i.val 0` (contradicting `prop_le` + `hhi i`).
- **`.split u c l r`** (`Chk.lean:89-90, 193-211`):
  - Branches on `n u < c` vs `¬ (n u < c)` (`c ≤ n u`).
  - Left child uses `(prop nd lo hi, hi.set u.val (c - 1))`: `n u < c` in `ℕ` implies `1 ≤ c` and `n u ≤ c - 1` (sound unconditionally even if `c = 0`, and our audit verified `min c = 2` across all 1,044 trees); `getD_set` preserves `hhi i` on all other indices (and even if `u.val ≥ hi.length`).
  - Right child uses `((prop nd lo hi).set u.val c, hi)`: `c ≤ n u` validates coordinate `u`, and `prop_le` validates all other coordinates.
- **`abs_of_chk`** (`Chk.lean:221-224`):
  - Supplies `lo = List.replicate 7 0` (`0 ≤ n i`) and `hi = capL g` (`(capL g).getD i.val 0 = capV (bF g) i` via `capL_getD`), applying `chk_sound` cleanly.

---

## 3. 7-Vertex Graph Classification Completeness (`D/*`, `S2..S7/*`, `Lv.lean`, `K4D9Q.*`) — **SOUND**

- **Soundness of `K4D9Q.Sound` / `Step` / `Fast`**:
  - Inspected `K4D9Q/{Defs,Sound,Step,Fast}.lean`: `level_one` proves `Good 1 NC [[0]] false h` (`L1 = [[0]]`), and each of the 6 applications of `level_step` (`th = 0, Emax = 1000, NC = [], disc = false`) swaps a minimum-degree vertex to label `n`, invokes the inductive level `lv<n>`, checks all non-rejected masks via `extOK` (supplied from `extOKf` via `extOK_of_f` + `chunk_ok`), and lifts `Good` back through `Good.of_rl`.
  - In `Cell.lean:102-135`, `ec_le h 7 le_rfl` bounds `ec h 7 ≤ 49 ≤ 1000` (and `0 ≤ ec h 7`), so `lv7` applies to **every** symmetric irreflexive Boolean relation `h` on `0..6`.
  - All three non-class disjuncts of `Good 7 NC L7 false h` are cleanly ruled out (`Cell.lean:131-135`):
    1. Core disjunct (`c < NC.length`): impossible since `NC = []`.
    2. `C_8` disjunct (`Good.Bij' φ 8 7`): impossible by `no_bij8` (`Cell.lean:110-114`, `Finset.card_le_card_of_injOn` from `Finset.range 8` into `Finset.range 7` yields `8 ≤ 7`).
    3. Disconnected disjunct (`false = true`): ruled out by `absurd hd (by decide)`.
  - Thus only the class disjunct `∃ j < L7.length, ∃ σ, Bij σ 7 ∧ ∀ a < 7, ∀ b < 7, adjR (L7.getD j []) a b = h (σ a) (σ b)` survives.
- **Independent Python verification of all classification modules** (parsed directly from `D/Small.lean`, `D/L7.lean`, all 88 `S2..S7/C*.lean` files, and `Lv.lean`):
  - Exact class counts `|L1..L7| = {1, 2, 4, 11, 34, 156, 1044}` (matching OEIS A000088 and `cls7.json` identically), every row mask strictly `< 2^b`, and pairwise isomorphism check confirmed **0** isomorphic duplicates among the 1,044 graphs in `L7`.
  - Verified exact `extOKf` (`DG`, `EC`, non-rejected mask list in order, and `witOK` `.cls` isomorphisms) for all **3,131** non-rejected masks across all **208** parents and **88** chunks (`S2`: 1, `S3`: 1, `S4`: 1, `S5`: 1, `S6`: 4, `S7`: 80), plus exact contiguous coverage of `Lv.lean`'s `hchk2..hchk7` dispatchers (`0` gaps, `0` overlaps).

---

## 4. `classify` Re-Indexing (`bI G (u ∘ σ) = bF g`, Diagonal Included) — **SOUND**

Inspected `K4D9H7/Cell.lean:117-146`:

- Defines `h a b := if hab : a < 7 ∧ b < 7 then (a != b) && !(decide (G.Adj (u ⟨a, hab.1⟩) (u ⟨b, hab.2⟩))) else false`.
  - Symmetry `Sym h 7` follows from `G.adj_comm`; irreflexivity `Irr h 7` follows from `(a != a) = false`.
- From `lv7`, obtains `j < L7.length`, `σ : Nat → Nat` with `hσ : Bij σ 7`, and `hiso : ∀ a < 7, ∀ b < 7, adjR (L7.getD j []) a b = h (σ a) (σ b)`.
- Builds `σ' : Fin 7 → Fin 7 := fun a => ⟨σ a, hσ.1 a a.2⟩`, injective by `hσ.2`.
- Checks `bI G (u ∘ σ') a b = bF (L7.getD j []) a b` for all `a, b : Fin 7`:
  - **Diagonal (`a = b`)**: `bI G (u ∘ σ') a a = 1` (by `G.loopless`) and `bF g a a = 1` (by the `if a = b then 1` branch). Exact match.
  - **Off-diagonal (`a ≠ b`)**: `hσ.2` gives `σ a.val ≠ σ b.val`, so `h (σ a) (σ b) = !(decide (G.Adj (u (σ' a)) (u (σ' b))))`. Via `hiso`, `adjR g a.val b.val = true ↔ ¬ G.Adj (u (σ' a)) (u (σ' b))`, giving `bI G (u ∘ σ') a b = bF g a b` in both cases.

---

## 5. Bridge Arithmetic & Statement Fidelity (`Cell.lean`, `F6.lean`, `MainC.lean`) — **SOUND**

- **Target statement (`K4D9F/MainC.lean:20-24`) vs `openCell9_70` (`Cell.lean:156-158`)**:
  - `openCell9_70` proves `OpenCell9 G C hC 7 0` from only `(hC8 : IsC2kFree G 4)`, `(hC : CCKP43M.IsStrongCliqueSet G C)`, and `(hdeg : ∀ v, G.degree v ≤ 9)` — no hidden weakening (it discards the unused bound `C.card + (inducedEdges G U).card ≤ 7 * 9 + hD 0`).
  - `K4D9F/F6.lean:21-26` (`le42_of_cells6_07_70`) is universe-polymorphic (`V : Type u`) and passes `openCell9_70 G hC8 C hC hdeg` into `le42_of_cells7_07`, cleanly discharging `(7,0)` and leaving the exact 6 open cells `(1,6), (2,5), (3,4), (4,3), (5,2), (6,1)`.
- **`capV = 3 + d_F` at $\Delta = 9$ (`K4D9A/Defs.lean:19`, `K4D9A/Close.lean:33-60`, `Cell.lean:187-197`)**:
  - Since `bI G u i i = 1`, `∑_{j : Fin 7} bI G u i j = 1 + d_F(i)`, so `capV (bI G u) i = 2 + ∑_j bI G u i j = 3 + d_F(i)`.
  - `nW_cap` bounds `|((Finset.univ \ U).filter (G.Adj (u i)))| ≤ 9 - d_U(u i) = 9 - (7 - (1 + d_F(i))) = 3 + d_F(i) = capV (bI G u) i`.
  - Since every `C`-edge is a `G`-edge (`hC.1`), `extNbrs C U (u i) ⊆ (Finset.univ \ U).filter (G.Adj (u i))`, yielding `hcap : ∀ i, (extNbrs C U (u i)).card ≤ capV (bF g) i`.
- **`need = 22 + |F|` (`Cell.lean:159-168, 200-224`, `Chk.lean:24-26`)**:
  - Contradiction hypothesis `hgt : 43 ≤ C.card`; `T = 0` gives `(C.filter avoiding U).card ≤ hD 0 = 0` (`avoid_hD`, `K4D10F/Cell51.lean:211-218`).
  - `acct3W` (`K4D10W/Gen.lean:18-37`) + `inK_le_inducedW` (`Gen.lean:44-47`) give `43 ≤ (inducedEdges G U).card + ∑ i, n i`.
  - `degU_bI` (`Cell.lean:83-93`) summed over `Fin 7` with `bI G u i i = 1` and `bI G u i j = bI G u j i` gives `∑_{i : Fin 7} d_U(u i) = 42 - 2|F|`; `two_le_sum` + `edgesAt_le` give `2 * (inducedEdges G U).card ≤ ∑ d_U = 42 - 2|F|`, hence `(inducedEdges G U).card ≤ 21 - |F|` and `22 + |F| ≤ sn n`.
  - Verified all 21 upper-triangular pairs `(i, j)` (`0 ≤ i < j ≤ 6`) appear once and only once in `needF` (`Chk.lean:24-26`).
- **`w70_bI` (`Cell.lean:38-81`)**:
  - `edgeWeight G u a b = 1 + bI G u a b` gives `cycWt = L + eL.length = 8 = 2 * 4`.
  - For each `t < eL.length`, `common_neighbors_ge_of_nonadj_sharp` (`KGLow/Step5Bipartite_Sharp.lean:233-266`) at `k = 4` (`k - 2 = 2`) turns `t + 3 ≤ min(|A_x|, |A_y|)` into `t + 1 ≤ |((N(x) ∩ N(y)) \ U)|`, and `c2k_of_simpleCycle_2k_list` (`KGLow/Staircase_Expand.lean:242-383`) derives a `C_8` contradicting `hC8`.

---

## 6. `ChkS` Glue & Tree Dispatch (`ChkS.lean`, `U/*`, `UB/*`, `UG/*`, `TAll.lean`) — **SOUND**

- **`K4D9H7/ChkS.lean:10-17`**:
  - `chk_split_of` takes explicit `hp : prop nd lo hi = lo2`, `h1 : hi.set u.val (c - 1) = hiL`, `h2 : lo2.set u.val c = loR`, plus child proofs `hl` at `(lo2, hiL)` and `hr` at `(loR, hi)`, and by `subst hp h1 h2; simp only [chk, hl, hr, Bool.and_self]` proves the **exact** unsplit `chk g nd lo hi (.split u c l r) = true`.
  - `chk_top` takes `hc : capL g = cap` and proves `chk g (needF g) (List.replicate 7 0) (capL g) t = true` from `[0, 0, 0, 0, 0, 0, 0]` (definitionally equal to `List.replicate 7 0`).
  - Therefore `K4D9H7.tall` (`TAll.lean:19`) proves the exact unsplit `chk` for every `j < L7.length`.
- **Exhaustive structural audit of all 230 active tree modules** (parsed directly from `.lean` source files):
  - **115** small-class modules (`U/C0..114.lean`): **1,005** classes with per-class `h<j>` theorems and exact contiguous `ok` dispatchers.
  - **39** big-class glue modules (`UB/J*.lean`) + **68** subtree modules (`UB/J*/P*.lean`): **122** subtrees (`≤ 40` leaves each) and **83** `chk_split_of` glue theorems + **39** `chk_top` theorems. Independently verified every `prop`, `hi.set`, `lo2.set`, `capL`, and child-box match across all 83 glues and 39 tops (**0** mismatches).
  - **7** group dispatchers (`UG/G0..6.lean`) + `TAll.lean`: exact contiguous partition of `0..1043` (**0** gaps, **0** overlaps).
  - **Reproducibility**: `emit70s.py` (`SPL=40, ML=60`) on `trees70p.jsonl` reproduces all **230 / 230** active tree modules byte-for-byte (`0` mismatches), and `perm7.py` bijectively maps `(cls7_orig.json, trees70b_0_1044.jsonl)` to `(cls7.json, trees70p.jsonl)` (`trees70b_0_1044.jsonl == trees70b_orig.jsonl`).

---

## 7. `decide` / Hygiene Audit & Independent Mirror Verification — **SOUND**

### `decide` & Proof-Hygiene Audit
- **Files scanned**: all **324** active `.lean` files in `K4D9H7` (`Chk`, `ChkS`, `Cell`, `Lv`, `D/{Small,L7}`, 88 `S2..S7/C*`, 115 `U/C*`, 68 `UB/J*/P*`, 39 `UB/J*`, 7 `UG/G*`, `TAll`) plus **19** upstream/driver files (`K4D9F/{F6,AxF6,E7,MainC}`, `K4D9A/{Defs,Rules,Paths,Close}`, `K4D9Q/{Defs,Sound,Step,Fast}`, `K4D10W/{Defs,Gen}`, `K4D10F/{Acct,Cell51,Frame}`, `KGLow/{Staircase_Expand,Step5Bipartite_Sharp}`) = **343 files**.
- **Forbidden keywords** (`sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial` outside comments): **0 hits**.
- **Superseded modules**: confirmed **0** active files in `K4D9H7`, `K4D9F/F6.lean`, or `K4D9F/AxF6.lean` import `K4D9H7.T.*` or `K4D9H7.TG.*`.
- **Every `decide` / `decide +kernel` occurrence in the 324 active `K4D9H7` files + `F6.lean` + `AxF6.lean` is strictly on concrete closed data** (or executable Bool-returning `decide` inside `def`):
  - `S2..S7/C*.lean`: 88 closed `extOKf ... = true := by decide +kernel`.
  - `Lv.lean`: 6 closed `L<n>.length = ... := by decide +kernel`.
  - `U/C*.lean`: 1,005 closed `chk (L7.getD j []) ... t<j> = true := by decide +kernel`.
  - `UB/J*/P*.lean`: 122 closed subtree `chk (L7.getD j []) ... = true := by decide +kernel`.
  - `UB/J*.lean`: 249 (= 83 × 3) closed `chk_split_of` side-condition `by decide +kernel` + 39 closed `chk_top` `capL` `by decide +kernel`.
  - `TAll.lean`: 1 closed `L7.length = 1044 := by decide +kernel`.
  - `Cell.lean`: 1 executable `decide (G.Adj ...)` inside `let h` + 5 trivial ground tactic calls (`0 < 3`, `3 ≤ 4`, `1 ≤ 7`, `false ≠ true`, `hD 0 = 0`).
  - `Chk.lean`: 3 executable Bool-returning `decide` calls inside `def chk` (not tactics).
  - `ChkS.lean`, `D/Small.lean`, `D/L7.lean`, `UG/G0..6.lean`, `F6.lean`, `AxF6.lean`: **0** occurrences.

### Independent Mirror Verification
1. **All 1,044 reconstructed Lean trees**: Parsed every `U/C*` tree and reconstructed every `UB/J*` tree directly from the `.lean` source files, then evaluated an independent from-scratch Python mirror of `K4D9H7.Chk` (`bF`, `needF`, `capL`, `prop`, `WOK`, `chk`) on all **1,044 / 1,044** classes at `([0]*7, capL g)`:
   - **Result**: **1,044 / 1,044 PASSED** (also matched `trees70p.jsonl` identically for all 1,044 classes).
   - **Stats**: **8,649** total leaves, max **216** leaves (`j = 189`, `|F| = 21`, `G[U] = I_7`), max depth **14** (`j = 22`, `|F| = 18`), `min c = 2`, `0` out-of-range `.cyc` `el` entries.
   - **Leaf witness breakdown**: `cyc`: 6,713, `p54`: 1,150, `p50`: 330, `p51e`: 212, `p4e`: 125, `k13p`: 37, `p51m`: 30, `p3w`: 29, `p52`: 22, `infeas`: 1 (`j = 1033`, empty non-edge graph `|F| = 0`, `G[U] = K_7`, `sum7 capL = 21 < 22 = needF`).
2. **Brute-force integer-vector routing check** (bypassing `prop`, directly routing every concrete feasible `n ∈ ∏ [0, capV_i]` with `∑ n ≥ 22 + |F|` through the parsed Lean tree and checking `WOK(bF g, n, w)` directly on `n`):
   - Tested 11 representative classes covering all 9 witness constructors, `infeas`, max leaves, and max depth:

     | Class `j` | `|F|` | `capL` | `needF` | Feasible `n`-vectors | Direct kills | Rules hit |
     |---:|---:|---|---:|---:|---:|---|
     | `0` | 18 | `[9,9,9,8,8,8,6]` | 40 | 297,082 | **297,082 (100%)** | `cyc`, `p51e`, `p52` |
     | `4` | 16 | `[8,8,8,8,7,7,7]` | 38 | 153,384 | **153,384 (100%)** | `cyc`, `p50` |
     | `5` | 14 | `[8,8,7,7,7,7,5]` | 36 | 70,260 | **70,260 (100%)** | `p54`, `cyc` |
     | `12` | 16 | `[9,8,8,8,7,7,6]` | 38 | 151,307 | **151,307 (100%)** | `cyc`, `p50`, `p51e`, `p51m` |
     | `13` | 17 | `[9,8,8,8,8,7,7]` | 39 | 216,844 | **216,844 (100%)** | `cyc`, `p51e`, `p51m`, `p52`, `p3w` |
     | `17` | 20 | `[9,9,9,9,9,8,8]` | 42 | 561,722 | **561,722 (100%)** | `cyc`, `p52` |
     | `22` | 18 | `[9,9,8,8,8,8,7]` | 40 | 302,064 | **302,064 (100%)** | `cyc`, `p3w`, `p51m`, `p52`, `p51e` |
     | `34` | 14 | `[9,7,8,7,6,6,6]` | 36 | 70,338 | **70,338 (100%)** | `p54`, `p50`, `p4e`, `cyc` |
     | `66` | 11 | `[6,7,7,6,6,6,5]` | 33 | 18,566 | **18,566 (100%)** | `cyc`, `k13p` |
     | `189` | 21 | `[9,9,9,9,9,9,9]` | 43 | 751,915 | **751,915 (100%)** | `cyc` |
     | `1033` | 0 | `[3,3,3,3,3,3,3]` | 22 | 0 | **0 (infeas)** | — |
     | **Total** | — | — | — | **2,593,482** | **2,593,482 (100%)** | all 9 witness types + `infeas` |

---

## Minor NITs (No Soundness Impact)

1. **`K4D9H7/Cell.lean:117`**: `classify` takes an unused parameter `(hu : Function.Injective u)` (only `G.adj_comm` and `G.loopless` are needed inside `classify`; `openCell9_70` passes genuine `hu0_inj` and uses `hu_inj` everywhere else).
2. **Superseded directories `K4D9H7/T/` and `K4D9H7/TG/`**: Still present on disk, though verified completely unreferenced by `TAll.lean`, `Cell.lean`, `F6.lean`, and `AxF6.lean`; safe to remove in a cleanup pass.
3. **`emit70s.py:21`**: Emits unused `open K4D9Q` in `U/C*`, `UB/J*`, `UB/J*/P*`, `UG/G*`, and `TAll.lean` (cosmetic).
4. **`K4D9H7/Lv.lean:7-94`**: Uses `public import` for the 88 `S2..S7` chunk modules (unlike `TAll.lean`'s private imports); however, `Cell.lean:6` imports `K4D9H7.Lv` privately, so downstream modules (`F6.lean`) are fully insulated.
