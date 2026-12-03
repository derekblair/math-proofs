Neon review of the K4D9 (3,3) close; not a proof; native review pending

# Adversarial Lean Review 4: K4D9 Cell `(3,3)` Close ($k = 4, \Delta = 9$)

Scope: adversarial mathematical and formal audit of the `(3,3)` closure (`K4D9P.QHV`, `K4D9P.Q33.{R,K16,K17,K6}`, `K4D9F.{C33,B8,AxB8}`) against `DESIGN_NU.md` §4, `K4D9P.{QH,W,R1,QGlue,QTree,QDefs}`, `K4D9P.Cell43.{BadQ,Comp,Count,Setup}`, `K4D9P.QT.{E16,E17}.*`, `K4D9P.L43.*`, `K4D9F.{B5,MainC,Cell50}`, and `K4D10M.SL` / `K4D10F.Cell51`.

---

## (1) `K4D9P/QHV.lean` — U-free Lemma QH (`HQ`, `CoreQ`, `coreQ_close`)

### Findings
- **INFO (`K4D9P/QHV.lean:25-30`, `K4D9P/QHV.lean:67-145`)**: Dropping `U`, dropping the degree bound, and keeping only the `←` direction of `cQ` (`adjQ cq a b = true → C.Adj (e a) (e b)`) in `HQ` is mathematically sufficient for `HQ.St_in_Lf`, `HQ.no_out`, and `HQ.deg`.
  - **Why `←` of `cQ` suffices**: Every use of `H.cQ` in `QHV.lean` is strictly positive:
    1. `HQ.qchain` (`QHV.lean:33-41`) turns each `adjQ cq`-step of a certified path in `pw` into a `C`-edge via `H.cQ`, and then into a `G`-edge via `H.sc.1`.
    2. `HQ.no_out` (`QHV.lean:94-108`) proves `coverC cq (St G e q x) (St G e q t) = true` by iterating over `p ∈ cq`, using `H.cqlt` and `H.cQ (adjQ_of_mem hp)` to get `C.Adj (e p.1) (e p.2)`, and applying `H.sc.2` against `C.Adj x t`. Extra `C`-edges inside `Q` not listed in `cq` only strengthen the real graph and never break covering of `cq` or validity of `cq`-paths.
    3. `HQ.deg` (`QHV.lean:126-145`) only needs `H.no_out`, `H.sc.1` (`C ≤ G`), `St_in_Lf`, and `hc.2` (`popc q S ≤ A`).
  - **Why "every `C`-neighbour of any `x ∉ Q` lies in `Q`" is mathematically sound under `qhCert`**:
    - Take any `x, t ∈ V \ Q` with `C.Adj x t`. Since `C` is a `SimpleGraph` (loopless), `t ≠ x` (`QHV.lean:111`).
    - Both `x` and `t` are outside `Q`, so `HQ.St_in_Lf` (`QHV.lean:67-83`) gives `St G e q x ∈ Lf` and `St G e q t ∈ Lf`: any mask `S_v ∉ Lf` has a certified 7-vertex `cq`-path `a :: l` (`pv q cq` ensures `Nodup`, all `< q`, `walkOK (adjQ cq)`) whose endpoints `a` and `lastOf a l` are `G`-adjacent to `v`; since `e` is injective on `< q` (`H.einj`) and `v ∉ Q`, `((a :: l).map e) ++ [v]` is an 8-vertex nodup closed `G`-chain (`HQ.c8_qpath`, `c8_of_vchain`), contradicting `H.free`.
    - For every `(p.1, p.2) ∈ cq`, `x, t ∉ Q` while `e p.1, e p.2 ∈ Q`, so the four vertex-coincidence disjuncts of `H.sc.2` are impossible; one of `x, t` must be `G`-adjacent to one of `e p.1, e p.2`, establishing `coverC cq S_x S_t = true`.
    - The pair check of `qhCert` then supplies via `hasP_elim` a 6-vertex nodup `cq`-path `a :: l` with `G.Adj x (e a)` (`hSa`) and `G.Adj t (e (lastOf a l))` (`hTb`). Together with `w = [t, x]` (`t ≠ x`, `G.Adj t x` by `(H.sc.1 hxt).symm`, and `t, x ∉ (a :: l).map e`), `((a :: l).map e) ++ [t, x]` has length `6 + 2 = 8`, is `Nodup`, and forms a closed `G`-chain `e a - ... - e (lastOf a l) - t - x - e a`, contradicting `H.free`.
    - Note that this forbids *every* `C`-edge outside `Q` (including any `C`-edge inside `U` when `U ∩ Q = ∅`), and for any `x ∉ Q` forces `N_C(x) ⊆ N_G(x) ∩ Q = e[S_x]`, whence `(C.neighborFinset x).card ≤ popc q (St G e q x) ≤ A`.
    - Compared with `K4D9P/QH.lean:86-145` (`no_W`, `qh_bound`), `QHV` removes the unused `U` / `deg ≤ 9` / `→` of `cQ` hypotheses cleanly; the core `C_8` arguments are identical and strictly cleaner.
- **INFO (`K4D9P/QHV.lean:148-193`)**: `HQ.relabel`, `CoreQ.ofCert`, `CoreQ.relabel`, and `coreQ_close` are sound:
  - `relabOK 7 τ (cqOf c0) (cqOf c) = true` (`K4D9P/Cell43/BadQ.lean:27-35`) checks `τ : {0..6} → {0..6}` injective, `adjQ (cqOf c0) a b = adjQ (cqOf c) (τ[a]) (τ[b])`, and pairs of `cqOf c0` in `< 7`. Thus `HQ G C e 7 (cqOf c)` pulls back along `e' = e ∘ τ` to `HQ G C e' 7 (cqOf c0)` (`HQ.relabel`), and `x ∉ e[0..6]` implies `x ∉ e'[0..6]` via `h1 : ∀ a < 7, τ[a] < 7`, so `CoreQ A c0 → CoreQ A c` has the right direction (matching `CoreA.relabel` in `BadQ.lean:77-81`).
  - `coreQ_close` (`QHV.lean:174-193`) sorts `C[Q]` degrees via `exists_sorted C e` (`QGlue.lean:265-283`), preserves edge count via `popc_qmOf_perm` (`QGlue.lean:255-262`), and invokes `hroot : PQ E cores survs 0 0` (`QTree.lean:234-258`, checked sound via `qt_sound`).
    - In the core branch (`⟨c, hc, hsub⟩`), `(cores[c] &&& qm) = cores[c]` yields `adjQ (cqOf cores[c]) a b = true → adjQ (cqOf qm) a b = true → C.Adj (e (τ a)) (e (τ b))` via `adjQ_cqOf_sub` and `cQ_qmOf`, constructing `HQ G C (e ∘ τ) 7 (cqOf cores[c])` directly (no `Cres` restriction needed because `HQ` only needs `←` of `cQ`) and concluding `(C.neighborFinset x).card ≤ A` for all `x ∉ e[0..6]`.
    - In the survivor branch (`hsv`), it returns `∃ τ`, a bijection on `{0..6}`, with `qmOf C (e ∘ τ) ∈ survs`.
  - No `BLOCKING`, `MAJOR`, or `MINOR` issues found in `QHV.lean`.

---

## (2) `K4D9P/Q33/{R,K16,K17}.lean` — Core Lists and `A = 5` Validity

### Findings
- **INFO (`K4D9P/Q33/R.lean:19-23`, `K4D9P/L43/Core/R0.lean`–`R4.lean`)**: All five canonical `R0..R4` QH certificates are independently verified valid in Python against the direct `qhCert` predicate, match `cqOf` of their declared 21-bit masks exactly, and satisfy `A' ≤ 5`:
  - `q0` (`R0`, mask `44336`, `|cq| = 7`, $C_7$): `A' = 3 ≤ 5` (max popcount in `lf_cert` is `3`).
  - `q1` (`R1`, mask `48177`, `|cq| = 8`): `A' = 5 ≤ 5` (max popcount `5`).
  - `q2` (`R2`, mask `48752`, `|cq| = 9`): `A' = 5 ≤ 5` (max popcount `5`).
  - `q3` (`R3`, mask `49058`, `|cq| = 10`): `A' = 4 ≤ 5` (max popcount `4`).
  - `q4` (`R4`, mask `63378`, `|cq| = 10`): `A' = 4 ≤ 5` (max popcount `4`).
  - Passing `(by decide)` to `CoreQ.ofCert` for `A = 5` is valid for all five (`R0..R4`). (Note `K4D9P/Q33/K17.lean` weakens `CoreA 4` of `L43/E17/K0.lean` to `CoreQ 5`, which is harmless because `K4D9F/C33.lean` only needs `5 < 8`.)
- **INFO (`K4D9P/Q33/K16.lean:14-15`, `K4D9P/Q33/K17.lean:14-15`, `K4D9P/QT/E16/Data.lean:12`, `K4D9P/QT/E17/Data.lean:12`, `K4D9F/C33.lean:139,146`)**: Core lists and relabellings match identically:
  - `E16`: `QT.E16.cores`, `Q33.K16.ok`, `L43.E16.K0.ok`, and `C33.lean:139` (`hk`) have the exact same 52-element `List Nat`. All 52 `CoreQ.relabel` calls (using `R.q0..R.q3`) were independently verified to satisfy `relabOK 7 τ (cqOf c0) (cqOf c) = true`.
  - `E17`: `QT.E17.cores`, `Q33.K17.ok`, `L43.E17.K0.ok`, and `C33.lean:146` (`hk`) have the exact same 22-element `List Nat`. All 22 `CoreQ.relabel` calls (using `R.q0`, `R.q4`) were independently verified to satisfy `relabOK 7 τ (cqOf c0) (cqOf c) = true`.
  - No `BLOCKING`, `MAJOR`, or `MINOR` issues found in `Q33/{R,K16,K17}.lean`.

---

## (3) `K4D9P/Q33/K6.lean` — Hand Lemma `k6_in_33`

### Findings
- **INFO (`K4D9P/Q33/K6.lean:21-82`, `K4D9P/Q33/K6.lean:85-125`)**: `k6_ab` (Step 2) and `k6_miss` (Step 3 replacement) are mathematically valid and strictly cleaner than `DESIGN_NU.md` §4.2 Step 3 (which used degree-9 double-counting):
  - `k6_ab` (`K6.lean:31-48`): for `u, w ∉ K` (`u ≠ w`, `G.Adj w u`) and distinct `a, b ∈ K` (`G.Adj u a`, `G.Adj w b`), picks four distinct remaining vertices `c0..c3 ∈ K \ {a, b}` (valid since `K.card = 6` and list lengths are `2, 3, 4, 5 < 6`) and builds the 8-cycle `u - a - c0 - c1 - c2 - c3 - b - w - u` via `K4D10M.c8_list`.
  - `k6_miss` (`K6.lean:85-125`): replaces `DESIGN_NU.md` §4.2 Step 3's double-counting (which needed $\Delta \le 9$) by a direct degree-free `C_8` argument using any two distinct `C`-neighbours `w1, w2 ∉ K` of `u ∉ K`:
    - If `u` misses two distinct `a, b ∈ K`, `k6_cov` on `u w1` and `a b` plus `k6_ab` forces `u` to have *no* `G`-neighbour in `K` (`hnone`, `K6.lean:97-105`).
    - Then `k6_cov` forces both `w1` and `w2` to miss at most one vertex of `K` (`hw`, `K6.lean:107-113`), so `w1` sees some `a' ∈ {a, b} ⊆ K` and `w2` sees some `b' ∈ K \ {a'}` (`d1, d2` picked via `pick` with list lengths `1, 2 < 6`).
    - `k6_two` (`K6.lean:51-67`) picks `c0, c1, c2 ∈ K \ {a', b'}` (list lengths `2, 3, 4 < 6`) and constructs the 8-cycle `u - w1 - a' - c0 - c1 - c2 - b' - w2 - u`; all 8 vertices are distinct (`u, w1, w2 ∉ K` pairwise distinct by `C.ne_of_adj hc1`, `C.ne_of_adj hc2`, `h12`; `a', c0, c1, c2, b' ∈ K` pairwise distinct) and all 8 edges lie in `G` (`hsc.1 hc1`, `hwa`, `hKG`, `hwb`, `(hsc.1 hc2).symm`).
  - Inside `k6_in_33` (`K6.lean:184-194`), `w1, w2` are validly picked from `(C.neighborFinset u).filter (· ∉ U)` avoiding `K.toList` (`length = 6 < 9`) and `w1 :: K.toList` (`length = 7 < 9`).
- **INFO (`K4D9P/Q33/K6.lean:128-173`, `K4D9P/Q33/K6.lean:200-236`, `K4D10M/SL.lean:32-85`)**: `k6_fin` and the `SL` / `y, z`-swap discharge in `k6_in_33` are sound and non-vacuous:
  - `k6_fin` (`K6.lean:128-173`) picks `a4 ∈ N_G(x) ∩ N_G(z) ∩ K` by pigeonhole on 3 distinct vertices `d1, d2, d3 ∈ K` (`tauto` from `mx`, `mz`), `a1 ∈ N_G(x) ∩ (K \ {a4})` from 2 vertices `e1, e2`, `a3 ∈ N_G(y) ∩ (K \ {a4, a1})` from 2 vertices `f1, f2`, and `a2 ∈ K \ {a4, a1, a3}` (all `pick` bounds `< 6`), then builds the 8-cycle `x - a1 - a2 - a3 - y - w - z - a4 - x` (`x, y, z, w ∉ K` pairwise distinct; `a1..a4 ∈ K` pairwise distinct; edges `x1, hKG, hKG, y3.symm, gyw, gwz, z4, x4.symm`).
  - `SL` invocation (`K6.lean:201-210`): defines `A = {w ∈ N_C(y) \ U : ¬ G.Adj w z}` and `B = {w ∈ N_C(z) \ U : ¬ G.Adj w y}`; when `2 < A.card` and `2 < B.card`, calls `K4D10M.sl G C hsc y z hyz hnyz A B hA hB hA3 hB3` (every hypothesis of `SL.lean:78-80` matches; `sl_c8` constructs `y - a1 - b1 - a2 - b2 - z - b3 - a3 - y`).
  - When `¬ (2 < B.card)` (`B.card ≤ 2`, `K6.lean:211-223`), `(K.toList ++ B.toList).length = 6 + B.card ≤ 8 < 9 ≤ |(C.neighborFinset z).filter (· ∉ U)|`, yielding `w ∈ N_C(z) \ (U ∪ K ∪ B)`, hence `G.Adj z w` and `G.Adj w y`; the swapped call `k6_fin ... hx hz hy wK hxz hxy (Ne.symm hyz) wx wz wy mx mz my (hsc.1 czw) gwy` matches every parameter of `k6_fin` with `(x, z, y, w)` cleanly.
  - When `¬ (2 < A.card)` (`A.card ≤ 2`, `K6.lean:224-235`), symmetrically picks `w ∈ N_C(y) \ (U ∪ K ∪ A)` and calls `k6_fin` with `(x, y, z, w)`.
  - **Non-vacuity**: The structural hypotheses of `k6_in_33` (`hU`, `hK`, `hKU`, `hKC`, `hind`, `hn`, `hsc`) are jointly satisfiable (e.g., `|V| = 12`, `U` independent of size 3, `K` a `C`-clique of size 6 disjoint from `U`, 3 remaining vertices `W'`, `C` = `K_6` on `K` union `K_{3,9}` between `U` and `K ∪ W'`, `G = K_{12} - E(U)`). Note `hind : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z` is satisfied at `y = z` by `SimpleGraph.loopless`.
  - No `BLOCKING`, `MAJOR`, or `MINOR` issues found in `Q33/K6.lean`.

---

## (4) `K4D9F/C33.lean` — Cell `(3,3)` Accounting and Discharge

### Findings
- **INFO (`K4D9F/C33.lean:34-153`)**: Every accounting and structural step in `openCell9_33` is verified sound with no gap:
  - **`E ≤ hD 3 = 17` (`C33.lean:43-47`)**: Calls `K4D10F.avoid_hD G hC8 C hC U 3 hT (by norm_num) hsp` (`K4D10F/Cell51.lean:211-218`, which wraps the $\Delta$-independent `avoid_le_del` + `K4D10F.ext_le`), and `hD 3 = 17` (`K4D10F/Frame.lean:88`).
  - **`n_x ≥ 25 − E` (`C33.lean:48-51`)**: Calls `K4D9F.nx_lb9` (`K4D9F/Cell50.lean:109-116`, combining `card_filter_U_add_inducedEdges_le9` on `U.erase x` at $\Delta = 9$, `K4D10F.meet_split`, and `K4D10F.meet_avoid`), giving `C.card ≤ E + (3 - 1) * 9 + |extNbrs C U x| = E + 18 + n_x`; under `42 < C.card` this yields `25 ≤ E + n_x`.
  - **`16 ≤ E` (`C33.lean:52-64`)**: `extNbrs C U x ⊆ H.neighborFinset x ⊆ G.neighborFinset x` gives `n_x ≤ G.degree x ≤ 9`; picking `x0 ∈ U` (`U.card = 3 > 0`) with `25 ≤ E + n_{x0}` yields `16 ≤ E`.
  - **`|Wset C U| = 7` (`C33.lean:66-77`)**: `K4D9P.Cell43.comp_shape` (`Cell43/Comp.lean:123-255`) at `T = 3` and `E ≥ 13` splits into `(Wset C U).card ≤ 7` or the `K₅ + K₃` (`5 + 3`) configuration with `E = 13`. Since `16 ≤ E`, the `5 + 3` branch contradicts `E = 13`, and `(Wset C U).card ≤ 6` contradicts `E ≤ C(|Wset|, 2) ≤ C(6, 2) = 15` (`avoid_le_choose`), forcing `(Wset C U).card = 7`.
  - **Counting & `A = 5 < 8` contradiction (`C33.lean:78-89`)**: `label` + `count_gen` (with `q33_pr_inj`, `prs_lt`, `prs_cover`, `hloop`, `wset_cover`, `wset_notU`, `mem_qmOf`) prove `E = popc 21 (qmOf H e)`. Since `U ∩ Wset = ∅`, `x0 ∈ U` satisfies `∀ a < 7, x0 ≠ e a`; thus `HQ.deg` bound `≤ 5` gives `n_{x0} ≤ (H.neighborFinset x0).card ≤ 5`, contradicting `25 ≤ E + n_{x0} ≤ 17 + 5 = 22` (`5 < 8`).
  - **Survivor `2097120` at `E = 16` (`C33.lean:91-137`)**: Independently verified `cqOf 2097120` has 16 edges = $K_6$ on labels `0..5` plus pendant edge `(0, 6)` (degree sequence `(6, 5, 5, 5, 5, 5, 1)`, nonincreasing). `q33_k6` (`C33.lean:32`, `by decide`) + `cQ_qmOf` certify that `K = (Finset.range 6).image (e ∘ τ)` is a 6-vertex `C`-clique disjoint from `U`. At `E = 16`, `card_filter_U_add_inducedEdges_le9` (`|C meeting U| + |inducedEdges G U| ≤ 27`) + `meet_avoid` (`43 ≤ |C| ≤ |C meeting U| + 16`) force `(inducedEdges G U).card = 0`, hence `∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z`, and `hn` + `hE : E = 16` give `9 ≤ ((H.neighborFinset x).filter (· ∉ U)).card` for all `x ∈ U`, matching every hypothesis of `K4D9P.Q33.k6_in_33`.
  - **Branching (`C33.lean:138-152`)**: `E = 16 ∨ E = 17` exhausts `16 ≤ E ≤ 17`; `QT.E16.survs = [2097120]` and `QT.E17.survs = []` match `QT/E16/Data.lean:14` and `QT/E17/Data.lean:14` and are checked by `decide +kernel`.
- **INFO (`K4D9F/C33.lean:36`)**: The fifth hypothesis of `OpenCell9 G C hC 3 3` (`hb : C.card + (inducedEdges G U).card ≤ 3 * 9 + hD 3`) is intentionally unused (`_`). This is harmless (strictly stronger proof): `C33.lean` re-derives `E ≤ 17` via `avoid_hD` and derives the tighter `|C meeting U| + |inducedEdges G U| ≤ 27` directly from `card_filter_U_add_inducedEdges_le9`, which at `E = 16` yields `|C| + e(G[U]) ≤ 43` (forcing `e(G[U]) = 0`, which `hb`'s `44` alone would not).
- No `BLOCKING`, `MAJOR`, or `MINOR` issues found in `C33.lean`.

---

## (5) `K4D9F/B8.lean`, `K4D9F/AxB8.lean`, `K4D9F/B5.lean`, `K4D9F/MainC.lean` — Wiring and Axiom Audit

### Findings
- **INFO (`K4D9F/B8.lean:18-23`, `K4D9F/B5.lean:33-40`, `K4D9F/MainC.lean:20-62`)**: `le42_of_cells8` states the exact 8 remaining `OpenCell9` hypotheses with the right `(u, t)` pairs and discharges `(3,3)` cleanly:
  - `MainC.lean:27-29` (`OpenCells9`) enumerates all 13 pairs `(u, t)` with `u + t ≤ 7` and `9u + hD t > 42`: `(0,7)`, `(1,6)`, `(2,5)`, `(3,3)`, `(3,4)`, `(4,2)`, `(4,3)`, `(5,0)`, `(5,1)`, `(5,2)`, `(6,0)`, `(6,1)`, `(7,0)`.
  - `B5.lean:33-40` (`le42_of_cells9`) discharges the 4 cells `(4,2)`, `(5,0)`, `(5,1)`, `(6,0)`, leaving 9 hypotheses in order: `(0,7)`, `(1,6)`, `(2,5)`, `(3,3)`, `(3,4)`, `(4,3)`, `(5,2)`, `(6,1)`, `(7,0)`.
  - `B8.lean:18-23` (`le42_of_cells8`) takes the exact 8 remaining hypotheses `(0,7)`, `(1,6)`, `(2,5)`, `(3,4)`, `(4,3)`, `(5,2)`, `(6,1)`, `(7,0)` and passes `openCell9_33 G hC8 C hC hdeg : OpenCell9 G C hC 3 3` in slot 4 (`c33`), matching every `(u, t)` position in `le42_of_cells9` verbatim. `C33` is imported privately (`import K4D9F.C33`).
- **INFO (`K4D9F/AxB8.lean:12-14`, `K4D9P/QT/E16/Data.lean`, `K4D9P/QT/E17/Data.lean`)**:
  - `AxB8.lean` runs `#print axioms` and `#audit_axioms` (transitive `Lean.collectAxioms`, `K4D9B/AxL/Cmd.lean:11-24`) on `K4D9F.le42_of_cells8` and `K4D9F.openCell9_33` (plus `K4D9P.Q33`, `K4D9P.HQ`, `K4D9P.CoreQ`, `K4D9P.coreQ_close`). A static token scan across all 129 source files in the `(3,3)` closure (`QHV`, `Q33/*`, `C33`, `B8`, `AxB8`, `B5`, `MainC`, `Frame`, `Cell50`, `L43/Core/R0..R4`, `QT/E16/*`, `QT/E17/*`) found zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`.
  - Independent exhaustive enumeration in Python over all $\binom{21}{16} = 20{,}349$ (`209` degree-sorted) and $\binom{21}{17} = 5{,}985$ (`88` degree-sorted) 21-bit masks confirmed `QT.E16.cores` covers `208/209` leaving the unique survivor `2097120`, and `QT.E17.cores` covers `88/88` leaving `[]`.
- **INFO (`DESIGN_NU.md:486`, `K4D9P/Q33/R.lean:23`, `K4D9P/Q33/K17.lean:15`)**: `DESIGN_NU.md` §4.3 Route B casually writes `R0..R3.cert` (omitting `R4`), whereas `QT.E17.cores` uses two relabellings of `R4` (`63394`, `63378`, `A' = 4 ≤ 5`). The Lean implementation (`Q33/R.lean:23`, `Q33/K17.lean:15`) correctly includes `R4` (`q4`).

---

## Summary of Classifications

- **BLOCKING**: 0
- **MAJOR**: 0
- **MINOR**: 0
- **INFO**: 11 (detailed above; no mathematical gaps, no vacuous hypotheses, no soundness or wiring errors)

Lean review 4: PASS (0 BLOCKING, 0 MAJOR, 0 MINOR; K4D9P.QHV, Q33.{R,K16,K17,K6}, K4D9F.{C33,B8,AxB8} mathematically sound and faithfully wired)
