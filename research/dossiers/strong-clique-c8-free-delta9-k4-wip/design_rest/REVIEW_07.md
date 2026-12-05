# Neon Review — Cell `(0,7)` at $\Delta = 9$ (`SCCyc(9..15)` + `LadSC` + `C07` + `E7`)

- **Scope**: Read-only review per `k4d9_lrev_scratch/NEON_BRIEF_07.md` (no `lean`/`lake` invoked; independent Python audit run under `nice -n 19 timeout 600` + `ulimit -v 1500000`).
- **Overall verdict**: **SOUND** (0 soundness gaps; 0 proof-hygiene issues; minor NITs noted below).

---

## 1. Checker Semantics (`K4D9S/SCC.lean` & `K4D10S/ChordSound.lean`) — **SOUND**

- **Bitboard & invariant (`K4D10S/ChordSound.lean:15-65, 174-266`)**:
  - `has A a b := A.testBit (16 * a + b)` and `add A a b := A ||| 2^(16*a+b) ||| 2^(16*b+a)` are collision-free for all `a, b, x, y < 16` (`has_add`, base-16 uniqueness).
  - `Inv g A F` requires `has A x y = true → g x y = true` and `has F x y = true → g x y = false` for all `x, y < 16`.
  - `cyc L` sets all undirected cycle edges `(i, (i+1) % L)` for `i < L`; `cyc_inv` establishes `Inv g (cyc L) 0` for any symmetric `g` with `L ≤ 16` containing the cycle.
  - `witOK L A c` checks `c.length == 8`, `nodupB c`, `∀ x ∈ c, x < L`, and `has A c[i+1] c[(i+2)%8]` for `i = 0..6`, i.e., a 7-edge path `c[1]–c[2]–…–c[7]–c[0]` in `A`. Adding closing edge `(c[0], c[1])` forms the exact 8-cycle checked by `C8free L g`.
- **Strong-clique cycle clauses (`K4D9S/SCC.lean:20-26`)**:
  - `dist4 L i j` checks all $\binom{4}{2} = 6$ pairwise inequalities among `{i, (i+1)%L, j, (j+1)%L}`.
  - `SCcl L g` asserts that for all `i, j < L` with `dist4 L i j = true`, at least one of the 4 cross pairs `(i, j)`, `(i, (j+1)%L)`, `((i+1)%L, j)`, `((i+1)%L, (j+1)%L)` is a `g`-edge. *(Note: `dist4` also holds at cyclic distance 2, where the clause is trivially satisfied by the connecting cycle edge; `SCCBridge` proves `SCcl` for all `dist4` pairs, and `sccyc.py` skips any clause already satisfied in `A`.)*
- **Tree checker & soundness (`K4D9S/SCC.lean:28-108`)**:
  - `.forb c t`: `witOK L A c = true` implies `c ≠ []` (hence `0 < L`), so all `c.getD k 0 < L ≤ 16`. If `g (c.getD 0 0) (c.getD 1 0) = true`, combining with `hpath` via `hI` contradicts `hfree : C8free L g`; thus the closing pair is `false`, and `has_add` + `hsym` preserve `Inv g A (add F ...)`.
  - `.split v w t1 t2`: checks `v < L`, `w < L` (so `< 16`), and delegates to `K4D10S.CS.split_comb`, which case-splits on `g v w : Bool` and preserves `Inv` using `hsym` on both branches.
  - `.clash a b`: checks `a < L`, `b < L`, `has A a b`, `has F a b`; `hI` derives `g a b = true` and `g a b = false`, contradiction.
  - `.empty i j`: checks `i < L`, `j < L` (hence `0 < L` and `(i+1)%L, (j+1)%L < L ≤ 16`), `dist4 L i j`, and all 4 cross pairs in `F`; `hI` forces all 4 `g`-entries to `false`, contradicting `hsc : SCcl L g`.
  - `scc_of_chk` wires `cyc_inv` into `chk_sound` cleanly. *(Good hygiene: `chk_sound` does not even need a looplessness hypothesis `hloop`, because unlike `ChordSound.deg` none of the 4 constructors uses vertex degrees.)*

---

## 2. Certificate Trees (`SCCCert.lean`, `c07d9/*`) & Graph Bridge (`SCCBridge.lean`) — **SOUND**

### Certificate trees & generators (`K4D9S/SCCCert.lean`, `k4d9/c07d9/{sccyc.py, emit_scc.py, trees.json}`)
- **Direct replay & cross-check (Python exact bit-mirror of `K4D10S.CS` + `K4D9S.SCC.chk`)**:
  - `emit_scc.py` applied to `trees.json` reproduces `K4D9S/SCCCert.lean` **byte-for-byte** (`True`).
  - Parsing `t9..t15` directly from `K4D9S/SCCCert.lean` matches `trees.json` identically for all 7 lengths `L = 9..15`, and every `okL` statement has the exact form `chk L tL (K4D10S.CS.cyc L) 0 = true := by decide +kernel`.
  - All 7 trees pass the exact Python mirror of `chk L tL (cyc L) 0`:

    | $L$ | `chk` | Nodes | `forb` | `split` | `clash` | `empty` | Max depth | Min `empty` cyc-dist |
    |---:|:---:|---:|---:|---:|---:|---:|---:|---:|
    | 9 | `True` | 77 | 52 | 12 | 0 | 13 | 25 | 3 |
    | 10 | `True` | 30 | 25 | 2 | 0 | 3 | 21 | 3 |
    | 11 | `True` | 44 | 35 | 4 | 0 | 5 | 33 | 4 |
    | 12 | `True` | 32 | 27 | 2 | 0 | 3 | 24 | 5 |
    | 13 | `True` | 29 | 26 | 1 | 0 | 2 | 27 | 6 |
    | 14 | `True` | 46 | 41 | 2 | 0 | 3 | 26 | 7 |
    | 15 | `True` | 33 | 30 | 1 | 0 | 2 | 31 | 7 |
    | **Total** | **7/7** | **291** | **236** | **24** | **0** | **31** | **33** | $\ge 3$ |

  - Zero self-splits (`v == w`); `sccyc.py` models unit propagations as `.split q0 q1 (solve A∪{q}) (.empty i j)`, giving even fewer `forb`s (236) than the `DESIGN_REST_NEON.md §4.1` preliminary survey (379).
  - **Independent SAT/backtracking check**: Independently confirmed without using `trees.json` that `SCCyc(L)` is **UNSAT** for all `L ∈ {8, 9, 10, 11, 12, 13, 14, 15, 16}` and **SAT** at `L = 7` (sanity check: model with 12 edges).

### Mathlib graph bridge (`K4D9S/SCCBridge.lean`, `K4D10M/{Bridge, SL}.lean`)
- `chkL` (`SCCBridge.lean:18-27`): `interval_cases L` for `9 ≤ L ≤ 15` matches each `L` to its exact `(tL, okL)`.
- `sc_no_cyc` (`SCCBridge.lean:29-59`): Universe-polymorphic (`{V : Type*}`), requires only `SC G H`, `¬ cycleGraph 8 ⊑ G`, and `9 ≤ L ≤ 15`.
  - Given `f : cycleGraph L ↪c H`, defines `G' : SimpleGraph (Fin L) := G.comap f`.
  - `hcopy : G' ⊑ G` holds via `f` (`f.injective` and definitional `G'.Adj a b = G.Adj (f a) (f b)`), so `hfree' : ¬ cycleGraph 8 ⊑ G'`.
  - `gOf G'` (`K4D10M/Bridge.lean:25-82`): symmetric (`gOf_symm`), and `c8free_of G' hfree'` maps any 8-cycle list in `gOf G'` via `nodup_of_nodupB` and `c8_of_eight` to `cycleGraph 8 ⊑ G'`, yielding `C8free L (gOf G')`.
  - `hcyc`: `f.toHom.map_adj (cyc_adj_succ L (by omega) i hi)` gives `H.Adj (f i) (f ((i+1)%L))` for all `i < L`; `hsc.1 : H ≤ G` transfers these to `gOf G' i ((i+1)%L) = true`.
  - `SCcl L (gOf G')` (`lines 40-57`): left-associative unpacking of `dist4` yields `d2 : i ≠ j`, `d3 : i ≠ (j+1)%L`, `d4 : (i+1)%L ≠ j`, `d5 : (i+1)%L ≠ (j+1)%L`. Applying `hsc.2` (`K4D10M/SL.lean:18-20`) to `hcyc i hi` and `hcyc j hj` yields the exact 8 disjuncts in order: the first 4 vertex equalities contradict `d2..d5` via `f.injective`, and the last 4 `G.Adj` disjuncts map via `gOf_true` to the 4 `SCcl` disjuncts.

---

## 3. Extended Strong-Clique Ladder (`K4D9M/LadSC.lean`) — **SOUND**

- **Table definitions & arithmetic (`LadSC.lean:17-40, 128-134`)**:
  - `Psc(0..15) = [0, 0, 2, 6, 12, 20, 30, 34, 40, 46, 52, 60, 66, 72, 78, 84]` extends `K4D10M.Lad.P(0..13)` by `[78, 84]` (`U_c(14) = 39`, `U_c(15) = 42`).
  - `hDsc(0..7) = [0, 3, 10, 17, 23, 30, 36, 42]`.
  - Independently re-verified in Python:
    - `ar1` (`8 ≤ m < 16`, `Psc (m-1) + 6 ≤ Psc m`): holds for all 8 values (min slack `0`).
    - `chk2`/`ar2` (`8 ≤ m < 16`, `a, b ≥ 1`, `a + b = m`): holds for all pairs (min slack `6`).
    - `chk3`/`ar3` (`8 ≤ m < 16`, `a, b ≥ 2`, `a + b = m + 1`): holds for all pairs (min slack `0`, unique tight split `(11, 6, 6)` corresponding to $K_6 \cdot K_6$).
    - `hDsc_superadd` (`a + b ≤ 7`): holds for all pairs (min nontrivial slack `2`, at `(2,5),(3,3),(3,4)`).
    - `Psc_hDsc` (`n < 16`, `Psc n ≤ 2 * hDsc (n / 2)`): holds for all 16 values (exact equality at odd `n = 2t+1`).
- **2-connected $\delta \ge 4$ / Dirac elimination (`d2c_sc`, `LadSC.lean:46-51`)**:
  - `KGLow.dirac_two_connected_cycle J h2 (s := 4) (by norm_num) hδ` (`KGLow/Woodall_Dirac.lean:49-52`) yields a simple cycle `p` of length `≥ min (Fintype.card X) 8 = 8` (since `hn8 : 8 ≤ Fintype.card X`).
  - `cycle_length_le hp` (`K4D10M/D2C.lean:16-21`) gives `p.length ≤ Fintype.card X ≤ 15`.
  - `cycleGraph_isContained_iff` (valid since `3 ≤ 8 ≤ p.length`) gives `cycleGraph p.length ⊑ J`, contradicting `hnoc p.length`.
- **Strong induction (`lad_sc`, `LadSC.lean:53-125`)**:
  - Base `m < 7`: `pc_le` gives `pc G S ≤ m*m - m = P m = Psc m`.
  - Base `m = 7`: `hd7` gives `pc G S ≤ 34 = Psc 7`.
  - Step `8 ≤ m ≤ 15`: exhaustive 4-way case split:
    1. `∃ v ∈ S, dS G v S ≤ 3`: `pc_erase` + IH on `S.erase v` (`m - 1`) + `ar1`.
    2. `∀ v ∈ S, 4 ≤ dS G v S`, `Conn G S`, and `∀ v ∈ S, Conn G (S.erase v)`: `two_conn` (`K4D10M/Ladder.lean:62-74`) establishes `KGLow.IsTwoConnected (G.induce S)` (matches `KGLow/Woodall_OpenSeg.lean:19-20` verbatim), `deg_induce` gives min degree `≥ 4`, `Copy.induce` transports `hnoc` to `G.induce S`, and `d2c_sc` derives `False`.
    3. `Conn G S` and cut-vertex `v ∈ S` with `¬ Conn G (S.erase v)`: `split_of_not_conn` partitions `S.erase v` into nonempty `A0, B0` (`v ∉ A0, B0`, `|A0|+|B0| = m-1`) with no cross edges; every edge of `G[S]` lies in `insert v A0` or `insert v B0` (sizes `≥ 2`, `< m`, summing to `m+1`); `pc_split` + IH + `ar3`.
    4. `¬ Conn G S`: `split_of_not_conn` partitions `S` into nonempty `A, B` (`|A|+|B| = m`, both `< m`) with no cross edges; `pc_split` + IH + `ar2`.
- **Edge-count wrapper (`comp_edges_le_sc`, `LadSC.lean:136-146`)**:
  - Uses `pc_induce` (`K4D10M/LadE.lean:17-36`), `lad_sc` on `Finset.univ`, `pc_univ` (`pc = 2 * edgeFinset.card`), and `Psc_hDsc` to conclude `J.edgeFinset.card ≤ hDsc (Fintype.card X / 2)`. Completely sound.

---

## 4. Statement Fidelity (`K4D9F/C07.lean`, `K4D9F/E7.lean`, `K4D9F/MainC.lean`) — **SOUND**

- `K4D9F/C07.lean:21-79` (`comp_bound_sc`, `sum_hDsc_le`, `ext_le_sc`):
  - For each component `c` of `delGraph (edgeInducedGraph G C hC.1) U` with `compHalfSum ... U ≤ 7`, `c.supp.ncard / 2 ≤ 7` implies `c.supp.ncard ≤ 15`.
  - `J := (delGraph H U).induce c.supp` embeds into `H := edgeInducedGraph G C hC.1` via `f := fun x => x.1.1` (injective; `del_adj` preserves adjacency).
  - `hnoc` rules out `L = 8` via `free_of G hC8` + `edgeInducedGraph_le`, and `9 ≤ L ≤ 15` via `K4D9S.SCC.sc_no_cyc G H (sc_of G C hC) (free_of G hC8)`.
  - `hd7` transfers 7-sparsity `(inK C K).card ≤ 17` to `(J.induce T).edgeFinset.card ≤ 17` via `pc_induce`, `pc_map`, `pc_le_two`, and `Finset.card_image_of_injective`.
  - `card_edgeFinset_delGraph_eq_sum_components` + `sum_hDsc_le` (induction using `hDsc_superadd`) yields `(delGraph H U).edgeFinset.card ≤ hDsc (compHalfSum H U)` for arbitrary `U` with `T ≤ 7` (directly reusable by `(1,6)` and `(2,5)`).
- `K4D9F/C07.lean:89-99` (`openCell9_07`):
  - Exact target type `OpenCell9 G C hC 0 7` from `K4D9F/MainC.lean:20-24` with **no hidden weakening** (in fact stronger: does not even require `hdeg : ∀ v, G.degree v ≤ 9` because `U = ∅` makes `∀ x ∈ ∅, G.degree x ≤ 9` vacuous in `card_edgeFinset_add_inducedEdges_le_delGraph`, and discards the unused `C.card + (inducedEdges G U).card ≤ 0 * 9 + hD 7` hypothesis).
  - `card_edgeFinset_add_inducedEdges_le_delGraph` at `U = ∅` gives `C.card + (inducedEdges G ∅).card ≤ (delGraph H ∅).edgeFinset.card`; `ext_le_sc` at `T = 7` gives `≤ hDsc 7 = 42`; `omega` concludes `C.card ≤ 42`.
- `K4D9F/E7.lean:21-26` (`le42_of_cells7_07`):
  - Universe-polymorphic (`V : Type u`), quantifies over `G, [DecidableRel G.Adj], hC8 : IsC2kFree G 4, C, hC : CCKP43M.IsStrongCliqueSet G C, hdeg : ∀ v, G.degree v ≤ 9`, and the exact **7** remaining `OpenCell9` hypotheses `(1,6), (2,5), (3,4), (4,3), (5,2), (6,1), (7,0)`, passing `openCell9_07 G hC8 C hC` into `K4D9F.le42_of_cells8` (`B8.lean:18-23` ← `B5.lean:33-40` ← `MainC.lean:31-62`).

---

## 5. `decide` & Proof-Hygiene Audit — **SOUND**

- Scanned all 6 target files (`SCC.lean`, `SCCCert.lean`, `SCCBridge.lean`, `LadSC.lean`, `C07.lean`, `E7.lean`), `AxE7.lean`, and 16 direct upstream files (`ChordSound`, `Bridge`, `Cyc8`, `SL`, `LadA`, `Ladder`, `LadE`, `D2C`, `DW`, `MainC`, `K4D9F/Frame`, `B8`, `B5`, `K4D10F/{Frame, Acct, Ext}`):
  - **0** code occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`, or `partial`.
- Every `decide` / `decide +kernel` occurrence in the target files is strictly on concrete closed data (or ground Bool contradictions):
  - `K4D9S/SCC.lean:36-38`: Bool-returning `decide (· < L)` inside `def chk` (not a proof tactic).
  - `K4D9S/SCC.lean:87, 99-102`: `by decide` proving ground `true ≠ false` / `false ≠ true`.
  - `K4D9S/SCCCert.lean:13, 17, 21, 25, 29, 33, 37` (`ok9..ok15`): `by decide +kernel` on closed ground Bool checks `chk L tL (K4D10S.CS.cyc L) 0 = true` for `L = 9..15`.
  - `K4D9M/LadSC.lean:19, 24-25, 131, 134`: `by decide` on closed finite checks (`m < 16` for `ar1`, `chk2 = true`, `chk3 = true`, `Fin 8 × Fin 8` for `hDsc_superadd`, `n < 16` for `Psc_hDsc`); lines `21, 23` are Bool-returning `decide` inside `def chk2`/`chk3`.
  - `K4D9S/SCCBridge.lean`, `K4D9F/C07.lean`, `K4D9F/E7.lean`: **0** occurrences of `decide`.

---

## Minor NITs (No Soundness Impact)

1. `K4D9M/LadSC.lean:3-4`: `public import K4D10M.Ladder` is redundant with `public import K4D10M.LadE` (which publicly imports `Ladder`).
2. `K4D9S/SCC.lean:31`: Constructor `T.clash` is unused across all 7 certificates `t9..t15` (all 31 leaves are `.empty`), though it is proved sound and matches `sccyc.py`'s defensive clash branch.
3. `K4D9F/AxE7.lean:2-3,9`: `AxE7.lean` does not directly import `K4D9S.SCCBridge` (which is privately imported by `K4D9F.C07`). Because `AxE7.lean` is a non-`module` file running `#print axioms` and `#audit_axioms` on `K4D9F.openCell9_07` and `K4D9F.le42_of_cells7_07`, `collectAxioms` still audits the full transitive dependency DAG of both theorems.
