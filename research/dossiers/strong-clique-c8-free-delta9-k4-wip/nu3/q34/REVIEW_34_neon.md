# Neon Review — k4d9 Cell (3,4), mknu uv-range Fix, and Rule R7

- **Scope**: Read-only review per `k4d9/nu3/q34/NEON_BRIEF_34.md` (no Lean/lake invoked).
- **Overall verdict**: **SOUND** (0 soundness gaps; 1 snapshot build-pending item: `K4D9R.Fam.F55` not yet emitted on disk at review time; minor NITs listed below).

---

## 1. Statement Fidelity — **SOUND** (build-pending note on `F55`)

- `K4D9F/MainC.lean:20-30` (`OpenCell9`, `OpenCells9`): **SOUND**. `OpenCell9 G C hC u t` matches the Tutte–Berge cell reduction (`U.card = u`, `compHalfSum (edgeInducedGraph G C hC.1) U = t`, 7-sparsity `(∀ K, K.card = 7 → (inK C K).card ≤ 17)`, `C.card + (inducedEdges G U).card ≤ u * 9 + hD t` → `C.card ≤ 42`). `OpenCells9` enumerates the exact 13 pairs `(u, t)` with `u + t ≤ 7` and `9u + hD t > 42` for `hD = [0, 3, 10, 17, 23, 30, 36, 49]`.
- `K4D9F/B7.lean:20-25` (`le42_of_cells7`): **SOUND**. Universe-polymorphic (`V : Type u`), quantifies over `G, hC8 : IsC2kFree G 4, C, hC : IsStrongCliqueSet G C, hdeg : ∀ v, G.degree v ≤ 9` and **exact 7** `OpenCell9` hypotheses `(0,7), (1,6), (2,5), (4,3), (5,2), (6,1), (7,0)`, passing `openCell9_34` into `le42_of_cells8` (`B8.lean:18-23` ← `B5.lean:33-40` ← `MainC.lean:31-62`).
- `K4D9F/C34.lean:51-60` (`openCell9_34_of`): **SOUND**. Proves `OpenCell9 G C hC 3 4` from the 5 family hypotheses `hF7s`, `hF8s`, `hF9a`, `hF73`, `hF55` (plus direct import of `K4D9R.D.F533.Q0.done`). Note: line 61 discards the `C.card + (inducedEdges G U).card ≤ 27 + hD 4` hypothesis because `acct3` + `avoid_hD` derive the sharper per-pattern bound directly from `hdeg` and `hsp`.
- `K4D9F/C34fin.lean:22-25` (`openCell9_34`): **SOUND** (signature-verified; **F55 pending emission**). Passes `K4D9R.Fam.{F7s,F8s,F9a,F73,F55}.fam` to `openCell9_34_of`.
  - **Snapshot status (pending build, not a logic gap)**: `K4D9R/Fam/{F7s,F8s,F9a,F73}.lean` are present on disk and match `hF7s/hF8s/hF9a/hF73` verbatim. `K4D9R/Fam/F55.lean` (imported at `C34fin.lean:9`) and `K4D9R/D/F55/` are not yet emitted at review time (queued behind `emit6_3.py` on vector 171 via `q55e.sh`/`qPipe.sh`). Audited `nu3/q34/emitfam.py:34-40,96-105`: its generated `F55.fam` statement matches `C34.lean:57-58` (`hF55`) verbatim.

---

## 2. The (3,4) Argument — **SOUND**

### Accounting & E bounds (`K4D9R/Setup.lean`, `K4D9R/Pat.lean`, `K4D9F/C34.lean`, `K4D10F/Cell51.lean`)
- `K4D9R/Setup.lean:58-122` (`acct3`): **SOUND**. Splits `C ⊆ Cin ∪ Ccr ∪ Cout`, bounding `|Cin| ≤ 3 - |F|`, `|Ccr| ≤ n_0 + n_1 + n_2`, `|Cout| = E`. With `|C| ≥ 43` and `E ≤ 23` (`avoid_hD` at `K4D10F/Cell51.lean:211-218` with `hD 4 = 23`), `40 + |F| - E` has no `Nat` underflow (`40 + |F| ≥ 40 > 23 ≥ E`), giving `HypJ ... (40 + |F| - E)`.
- `K4D9R/Pat.lean:15-53` & `Setup.lean:44-52,129-153` (`pattern_rep3`, `HypJ.relabelU3`): **SOUND**. Every 3-vertex adjacency pattern relabels via `S3` to one of the 4 reps `REPS3[r]` (`r < 4`, length `r`), preserving `gU`, `Fdeg`, and `∑_{x<3} n_x`, yielding `H1 : HypJ ... (REPS3[r]) (40 + r - E)`.
- `capU` sum & `16 ≤ E` (`C34.lean:90-94`, `K4D9U3/Box.lean:58-65`, `K4D9U3/World.lean:112-152`): **SOUND**. `capU F x = 9 - (2 - dF F x)` sums to `21 + 2r` (`21, 23, 25, 27` for `r = 0..3`). Combined with `40 + r - E ≤ ∑ n_x ≤ 21 + 2r`, this forces `E ≥ 19 - r ≥ 16`.

### Component shapes (`K4D9R/Comp.lean`)
- `comp_shape4` (`Comp.lean:86-220`): **SOUND**. For `T = ∑ t(c) = 4` and `E ≥ 16`, exhaustively covers all partitions of `4`:
  - `4` → `|W| ≤ 9`;
  - `3 + 1` → `|W| ≤ 9` or `Sep2` sets of sizes `7 + 3` covering `W`;
  - `2 + 2` → `|W| ≤ 9` or `Sep2` sets of sizes `5 + 5` covering `W`;
  - `2 + 1 + 1` → `E ≥ 16` forces tight sizes `5, 3, 3` and `ec = 10, 3, 3`, hence pairwise `Sep2` cliques `K5 + K3 + K3` covering `W`;
  - `1 + 1 + 1 + 1` → `∑ ec ≤ 12 < 16`, contradiction.
- Every case of `comp_shape4` is closed in `C34.lean:125-287`:
  - `|W| ≤ 9`: `E ≥ 16 > C(6,2) = 15` forces `q ∈ {7, 8, 9}` (`C34.lean:128-142`); each of `q = 7`, `q = 8` (`E ≤ 21` / `22 ≤ E ≤ 23`), `q = 9` (`E ≤ 21` / `22 ≤ E ≤ 23`) is closed.
  - `7 + 3`, `5 + 5`, `K5 + K3 + K3`: all three branches are closed (`C34.lean:165-287`).

### Classification & core degree bounds (`K4D9Q/*`, `K4D9R/Cores.lean`, `K4D9R/Close.lean`)
- `K4D9Q/Step.lean:140-229` (`level_step`), `Fast.lean:52-63` (`extOK_of_f`), `Post.lean:18-33` (`post_step`), `Glue.lean:62-75` (`good_close` using U-free `HQ.deg` in `K4D9P/QHV.lean:126-145`): **SOUND**.
- All level thresholds `(n+1)d ≤ 2E → thp ≤ E - d` in `K4D9Q/Lv.lean:115-357` (`lv1..lv9b`), all chunk partitions (`S2..S9b`, `P8`, `P8b`) are contiguous and cover exact list lengths (`L1..L8` = `1,1,2,4,14,78,275,412`; `L8s = 20`; `L9a = 247`, matching `q34data.json`), and all 13 `C5` (`A = 5`) + 9 `C6` (`A = 6`) cores in `K4D9Q/Cores.lean` match `K4D9Q/QC/C5_0..C6_8` and `K4D9R/Cores.lean`.
- `3*A < 40 + r - E` at every `classify` call site in `C34.lean`:
  - `A = 5` (`q=7`, `q=8/E≥22`, `q=9/E≥22`, `7+3`, `5+5`): `15 < 17 ≤ 40 + r - E` (`E ≤ 23`). **SOUND**.
  - `A = 6` (`q=8/E≤21`, `q=9/E≤21`): `18 < 19 ≤ 40 + r - E` (`E ≤ 21`). **SOUND**.
- `K4D9R/Close.lean`, `Glue2.lean`, `Cls3.lean`, `Count.lean`: **SOUND**. `avoid_eq_ec` + `cat2_ec` + `iso2` + `cls3` + `k533_adj` accurately link `E`, `adjR`/`adjS`, and `hOf`.

### Family E-ranges & `ClassDone` / `JobsDone` semantics (`K4D9R/Job.lean`, `K4D9U3/Box.lean`, `K4D9R/Fam/*.lean`)
- Every family statement's `E` preconditions are implied at its `C34.lean` call site:
  - `hF7s` (`16 ≤ ec`): implied by `hE16` (and `ec ≤ C(7,2) = 21 ≤ 23`).
  - `hF8s` (all 20 classes of `L8s`): `P8` restricts to `[16, 21]` (actual `E ∈ [16, 18]`).
  - `hF9a` (all 247 classes of `L9a`): `lv9a` restricts to `[16, 21]` (actual `E ∈ [16, 21]`).
  - `hF73` (`16 ≤ ec ≤ 23`): implied by `hE16` and `hE23` (and `ec eB 3 ≤ 3 ⇒ ec eA 7 ≥ 13 ≥ 10` for `lv7`).
  - `hF55` (`16 ≤ ec`): implied by `hE16` (and `ec eA 5, ec eB 5 ≤ 10 ⇒ ec eA 5, ec eB 5 ≥ 6` for `lv5`, sum `≤ 20 ≤ 23`).
  - `F533/Q0` (`K533`, `E = 16`): exact match via `k533_adj` (`C34.lean:47,252-287`).
- `ClassDone` / `JobsDone` (`K4D9R/Job.lean:20-42`) vs `HypJ` (`K4D9U3/Box.lean:40-93`): **SOUND**. `JobsDone q cq E` quantifies over all `r < 4` and all `(V : Type u), G, C, uu, e`, refuting `HypJ ... (REPS3[r]) (40 + r - E)`. `jobs_of` sets `R = bx r E = boxVecs (capU ...) (40 + r - E)`, so `classOK` holds tautologically and `dom_box` reduces any `HypJ` to some `m ∈ bx r E` with `Hyp ... m`.

---

## 3. `mknu` uv-range Fix (`nu3/mknu.py`) — **SOUND** (for `NU = 3`)

- `nu3/mknu.py:80-91`: Pair-bit patterns (`uv < 16`, `maskOf 16` after `acc + 2 ^ uv`, `List.range 16).(foldl (fun acc uv|all fun uv)`) are replaced with `NU * NU = 9` **before** label patterns (`List.range 16`, `< 16`, `maskOf 16`) are replaced with `L = 2^NU = 8`.
- Full diff (`K4D9P/*.lean` vs `K4D9U3/*.lean`) and grep for `16`, `4`, `range`, `maskOf`, `popc`, `uv` across all 22 files in `K4D9U3/*.lean` confirms:
  - All `(u, v)` pair loops/bounds use `9` and `/ 3`, `% 3` (`Check.lean:119-120,133`, `CtxT.lean:23-24`, `TabSpec.lean:76,83-84`, `R1.lean:133-134,140-141`).
  - All label loops/bounds use `8` (`Check.lean:172`, `Cert.lean:45,144`, `CertX.lean:477,535`, `R6B.lean:60,92,143`, `Sound.lean:132`).
  - All `U`-vertex ranges use `3`; `capU` uses `9 - (2 - dF F x)` (`World.lean:133,146` uses `= 2`); `boxVecs`/`dom_box`/`HypJ.big` are 3-coordinate.
  - The sole remaining code literal `4` in `K4D9U3/*.lean` is `R6B.lean:44` (`l.length + l2.length == 4`), which is `6 - 2` (two disjoint Q-paths totalling 6 vertices for a C8), independent of `NU`.
- **NITs**:
  - Stale `NU = 4` docstrings/comments/identifier names remain in `K4D9U3/{Check.lean:100,102, Cert.lean:8, Aut.lean:16-38 (perms4/image_perm4), World.lean:7-8, Sound.lean:8, Box.lean:7}`.
  - `nu3/mknu.py:78` is redundant with line 72 (`\bK4D9P\.` already substituted). `mknu.py:32` (`Box` patch) is gated on `NU == 3` (fine for `NU = 3`; other `NU` would require a `patch_<NU>/Box.lean`).

---

## 3b. New Rule R7 (`K4D9R/R7.lean`), `Job6.lean`, and Generators — **SOUND**

### `K4D9R/R7.lean` & `K4D9R/Job6.lean`
- `kadj` / `kadj_sound` (`R7.lean:19-21,151-165`): **SOUND**. On `[0, 3 + q)`, `x < 3, y < 3` uses `x != y && !isF F x y` → `G.Adj (uu x) (uu y)` via `H.gU`; mixed pairs use `lookup asg (· - 3) = lamN` → `G.Adj` via `mem_lamN`; `x ≥ 3, y ≥ 3` uses `adjQ cq` → `C.Adj` via `H.cQ` → `G.Adj` via `H.sc.1`.
- `vtx` / `vtx_inj` (`R7.lean:149,167-175`): **SOUND**. Injectivity of `x < 3 ↦ uu x`, `x ≥ 3 ↦ e (x - 3)` on `[0, 3 + q)` follows cleanly from `H.uinj`, `H.ue` (`U ∩ Q = ∅`), and `H.einj`.
- `c8ok` / `c8ok_false` (`R7.lean:23-25,177-206`): **SOUND**. Checks `w.length == 8`, `w.Nodup`, `∀ x ∈ w, x < 3 + q`, and cyclic `kadj`; maps via `vtx_inj` to `c8_list`, contradicting `H.free`.
- `recL7` / `GX7` / `c8_leaf` / `chkX7_sound` / `recL7_consX` / `recL7_true` / `not_hyp_of_rec7` (`R7.lean:27-140,208-258`): **SOUND**. Out-of-bounds `.c8 i` returns `wl.getD i [] = []`, for which `c8ok` is `false` (`c8_leaf:81-82`). Soundness holds for arbitrary `wit` and `wl`. Universe-polymorphic (`V : Type*`).
- `K4D9R/Job6.lean:16-23` (`jobs_of6`): **SOUND**. Bridges `job_core` directly to per-vector `¬ Hyp` (accepting either `not_hyp_of_closed` or R6/R7 `not_hyp`).

### Motivating vector `55/13_13/F2/[6, 8, 8]` (`vectors_55.json[171]`)
- Independently verified via `ctx3.py`: the sole CertX-open vector across all 1,285 vectors in the 6 families. Its open labelling (`K5#1` all `7`, `K5#2` `[6,6,6,0,0]`) passes `cond`, `wcheck`, and `r6all` (`adm(0)` has 5 masks, `nW_0 = 1`, `nW_1 = nW_2 = 0`), and is refuted by R7 via `w = [0, 3, 1, 2, 4, 5, 6, 7]` (`u0-e0-u1-u2-e1-e2-e3-e4-u0`), which is `Nodup`, `< 13`, and has all 8 edges in `kadj`.

### Generators (`mk_emit6_3.py`, `emit6_3.py`, `emitdone.py`, `bldfam.py`)
- `mk_emit6_3.py` → `emit6_3.py`: **SOUND**. `kadj`, `c8find` (complete DFS from minimum cycle vertex `s0`), `lean7`/`lean6`/`leanX`, `Part`/`Comb`/`Final` chaining (with `public import` keeping earlier `Part` theorems in scope across `Comb` splits), and `not_hyp` signature match `R7.lean`.
  - **NIT 1 (`emit6_3.py:22`)**: `emit6_3.py` still has hardcoded `CUT = 100` (was not regenerated after `emitB13.py:19` changed to `int(os.environ.get("CUT", "100"))`).
  - **NIT 2 (`K4D9R/R7.lean:3`, `emit6_3.py:229,232`)**: Unlike `R6B`/`R6`, `R7.lean` combines Bool + Mathlib graph parts in one file (`public import K4D9U3.R6`), so `Part*`/`Comb*` modules emitted by `emit6_3.py` import Mathlib (potential build-RAM cost under the 1000 MiB cap, not a soundness issue).
  - **NIT 3 (`emit6_3.py:238-241`)**: `Final.lean` omits `theorem wf : wfB ... = true` (harmless; `Q*.lean` proves `cqlt` and `REPS3_Fdeg` proves `Fdeg`).
- `emitdone.py` `r6` branch (`lines 47-56,63,72-76,83`): **SOUND**. `cls6` uses `k.startswith('%s/%s/' % (fam, i))` (no prefix collision); lambda `fun V _ _ G C _ _ uu e => ...` has exact 9 binders matching `jobs_of6`; `not_hyp_of_closed` is in scope via `K4D9R.Job → K4D9U3.Box → K4D9U3.Sound`.
- `bldfam.py` (`lines 22-48`): **SOUND against silent closing-module changes**. Line 36 `assert old == newi` explicitly aborts if a smaller `CUT` increases the number of `Comb` modules (crossing 90 `Part` imports) and changes the closing module name. `c.sh:19` (`[ $DONE/$m -nt $f ]`) ensures rewritten `Part`/`Comb` files are rebuilt under `RESUME=1`. Coordinate concatenation `''.join(map(str, v['m']))` (`line 26`) is injective since `m_x ≤ capU ≤ 9`.
  - **NIT 4 (`bldfam.py:32,36`)**: `emitB13.py` overwrites files in `SRC` at line 32 *before* `assert old == newi` at line 36; if the assertion trips, `SRC` is left partially updated on disk (though the script aborts loudly and Lean compilation would reject any mismatch).
  - **NIT 5 (`bldfam.py:23,32-34`)**: `reemit` matches R6/R7 vector modules too and invokes `emitB13.py` (which defers R6 vectors and leaves `index` empty, raising `KeyError` at line 34 — safe fail-stop, cannot corrupt `SRC`).

---

## 4. Proof Hygiene Grep — **SOUND**

- Scanned all **4,626** `.lean` files across `K4D9R`, `K4D9Q`, `K4D9U3`, `K4D9F/C34*.lean`, `K4D9F/B7.lean`, `K4D9F/AxB7.lean`, `K4D9F/MainC.lean`:
  - **0** code occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `@[implemented_by]`, `@[extern]`, `opaque` (only 1 comment hit: word "axiom" in `K4D9F/AxB7.lean:6`).
  - All `by decide` / `by decide +kernel` tactics (**107** non-generated + **25,514** generated) are strictly on closed concrete `Bool`/`Nat`/`List` data, small bounded finite quantifiers (`Bool`, `< 4`, `< 11`), or ground contradictions (`false = true`, `1 ≤ 2`, `3 ≤ 4`, `0 < 3`).
