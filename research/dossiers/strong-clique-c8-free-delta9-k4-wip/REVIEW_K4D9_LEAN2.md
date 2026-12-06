Neon review of K4D9A/K4D9B; not a proof; native review pending

# Adversarial Lean Soundness Review 2: `K4D9A` (Gate 0A) & `K4D9B` (Gate 0B)

**Scope:** Fresh, independent mathematical and formal-statement soundness audit of `K4D9A` (`Rules`, `Paths`, `Defs`, `Close`, `Ax`, `T/T0..T1`, `gen/emit0a.py`), `K4D9B` (`SCCut`, `QHN`, `QH25`, `SCD`, `SCB`, `Att`, `Ax`, `Q/Q0..Q2`, `S/H10..H11`, `D/All`, `A/H10..H11`, `gen0b/emit*.py`), and `K4D9P/WF.lean`, cross-checked against `GATE0A.md`, `GATE0B.md`, `GATE0C.md`, `K4D10Z/Sound.lean`, `K4D10S/ChordSound.lean`, `exp05/orbits141.json`, and `gen0b/b0data.pkl`.

---

## (1) Gate 0A Rules (`K4D9A/Rules.lean`, `K4D9A/Paths.lean`)

### Rule-by-rule correspondence with `GATE0A.md` §1

| GATE0A rule | Lean theorem | Faithful? | Hypotheses satisfiable & provided by (7,0) cell? |
|---|---|---|---|
| `K13P` (`GATE0A.md:45-49`) | `K4D9A.k13p` (`Rules.lean:48-77`) | **Yes.** Explicit $C_8$ `v - a - t - u0 - p - c0 - q - b - v` (`k13p_core`, `Rules.lean:26-46`) after pigeonhole finds a collision among `Rx, Ry, Rz ⊆ N`. | **Yes.** `h0x/y/z`, `hvx/y/z`, `[v, u0, x, y, z].Nodup` come from $G[U]$; `Rx/y/z := CN G W (u v) (u t) ⊆ N_W(u v)` satisfy `r ≠ u0` because $R_t \subseteq W$ and $u_0 \in U$ with $U \cap W = \emptyset$; `|R_t| ≥ 3` comes from `K4D10M.sl_cn`; `|N_W(u v)| ≤ cap_v` comes from `Δ ≤ 9`. Satisfiable (no vacuous hypotheses). |
| `P3W` (`GATE0A.md:51-58`) | `K4D9A.p3w` (`Rules.lean:111-157`) | **Yes (strictly stronger).** Takes middle set `A` (`|A| ≥ 4`), side sets `B, D` (`|B|, |D| ≥ 3`, `max(|B|,|D|) ≥ 4`), `|N| < |A|+|B|` and `|N| < |A|+|D|`. No $G[U]$-edges among `{a,b,d}` needed. | **Yes.** All hypotheses follow from $G[U]$ non-edges `v ≁ a, b, d`, `sl_cn`, and `|N_W(u v)| ≤ cap_v`. Because `v ≁ a, b, d` and every `r ∈ A ∪ B ∪ D` satisfies `v ~ r`, distinctness from `{v, a, b, d}` is automatic. Satisfiable. |
| `P5_Pair` (`GATE0A.md:60-66`) | `K4D9A.p5pair` (`Paths.lean:271-291`) | **Yes.** Proved via `sl_cn` + case split on `α` (`alpha5`, `Paths.lean:200-211`) and `β` (`beta5`, `Paths.lean:214-242` with `sc_force`). Oracles `o5_0`, `o5_1e`, `o5_1m`, `o5_2` (`Paths.lean:107-180`) cover all possible 0-, 1-, and 2-connector shapes of a 5-vertex $(U \cup W)$-path (1-connector right-end reduces to `o5_1e` by swapping `x, y`). | **Yes.** `SC G C`, `v, x, y ∉ W`, `v ≠ x, y`, `v ≁ x, y`, `X_t ⊆ N^C_W(t)`, `|X_t| ≥ 3` are all directly provided by the (7,0) cell (indeed even without needing $H - U$ edgeless). `x ≠ y` is implied by `P5O`'s `Nodup`. Note `p5pair` concludes `cycleGraph 8 ⊑ G` directly (internally using `by_contra hfree` for `sl_cn`). Satisfiable. |
| `P5P4_Pair` (`GATE0A.md:68-74`) | `K4D9A.p5p4pair` (`Paths.lean:294-329`) | **Yes (slightly cleaner in case $\gamma$).** Splits on `α` (`alpha5`), both nonempty (`beta5`), one empty + one nonempty (`gamma4`, `Paths.lean:245-268`, which works even if the nonempty `CN` has size 1 rather than $\ge 2$), and both empty (`beta5` with dummy `z := v`). | **Yes.** Requires `|X_v| ≥ 2, |X_x| ≥ 2, |X_y| ≥ 3` (`y` fixed as the $\ge 3$ endpoint; `emit0a.py:50` swaps `x, y` and reverses both paths if `m_y < 3`). Uses `P4O G W 3 x y v v` (passing `v` twice for `v1, v2`). Satisfiable. |
| `P4_Edge` (`GATE0A.md:76-82`) | `K4D9A.p4edge` (`Paths.lean:376-414`) | **Yes.** Proved via `sl_cn` + `p4e_alpha` (`Paths.lean:362-373`) + 4-way symmetry reduction to `p4e_beta` (`Paths.lean:332-359`, `|Y2| ≥ 4`). | **Yes.** All 4 symmetries (`4 ≤ |X1|`, `|X2|`, `|Y1|`, `|Y2|`) map edges/non-edges and `hz1, hz2` accurately (`Paths.lean:399-414`). In `p4e_beta`, automatic distinctness `w1 ≠ p1` and `w2 ≠ p2` (from `hz1, hz2`) combines with explicit `exists_ne1/2/3` choices to give all 6 pairwise inequalities among `{w1, w2, p1, p2}`. Satisfiable. |

### Verification of the dropped `P3W` hypothesis (`r0 + r1 + r2 ≥ cap_v + 3`)

- **[INFO] `K4D9A/Rules.lean:11-13, 111-157` — Dropped `P3W` hypothesis is strictly redundant:**
  In `GATE0A.md:52`, with sorted $r_0 \le r_1 \le r_2$, the hypotheses are $r_0 \ge 3$, $r_1 \ge 4$, $r_0 + r_2 > \operatorname{cap}_v$, and $r_0 + r_1 + r_2 \ge \operatorname{cap}_v + 3$. Since $r_0 + r_2 \ge \operatorname{cap}_v + 1$ and $r_1 \ge 4$, we automatically get $r_0 + r_1 + r_2 \ge \operatorname{cap}_v + 5 \ge \operatorname{cap}_v + 3$. In `Rules.p3w`'s unsorted formulation (`hAB : N.card < A.card + B.card`, `hAD : N.card < A.card + D.card`, `hB3 : 3 ≤ B.card`, `hD3 : 3 ≤ D.card`, `hBD4 : 4 ≤ B.card ∨ 4 ≤ D.card`), we have $|A| + |B| + |D| \ge |N| + 1 + 3 = |N| + 4$ (and even $\ge |N| + 5$ using `hBD4`), which in the $|A \cap B| \le 1$, $|A \cap D| \le 1$, $|A \cap B \cap D| \ge 1$ branch of inclusion–exclusion (`Rules.lean:143-151`) forces $|B \cap D| \ge (|A|+|B|-|N|) + |D| - 1 - 1 + 1 \ge 3 \ge 2$. The dropped condition is genuinely implied with margin $\ge 1$ (and margin $+2$ from GATE0A's exact hypotheses).

- **[INFO] `K4D9A/Paths.lean` vs `K4D9A/Defs.lean` — Connector generality:**
  `Paths.lean` proves `p5pair`, `p5p4pair`, and `p4edge` for arbitrary `P5O`/`P4O` path oracles (arbitrary connectors), whereas `Defs.Cl9A` (`Defs.lean:33-65`) only exposes 0/1/2-SL-connector forms for `P5_Pair` (`P50Cl`, `P51eCl`, `P51mCl`, `P52Cl`) and 0-connector forms for `P5P4_Pair` (`P54Cl`) and `P4_Edge` (`P4ECl`). This matches the 141 orbits (`GATE0A.md:104-107`: 0 connectors in all 11 `P5P4_Pair` and 1 `P4_Edge` witnesses; 0 TP connectors anywhere).

---

## (2) Gate 0A Closers & Table (`K4D9A/Defs.lean`, `K4D9A/Close.lean`, `K4D9A/T/T0..T1.lean`, `gen/emit0a.py`)

- **`capV b v = 2 + Σ_j b v j` (`Defs.lean:19`, `Close.lean:21-60`):** **Exact and sound.**
  In `Close.bI`, `bI G u i j = if G.Adj (u i) (u j) then 0 else 1`. Since `G` is loopless, `bI G u i i = 1`, so $\sum_{j \in \mathrm{Fin}\,7} b(i, j) = 1 + (6 - \deg_{G[U]}(u_i)) = 7 - \deg_{G[U]}(u_i)$. Hence $\mathrm{capV}(b, i) = 2 + (7 - \deg_{G[U]}(u_i)) = 9 - \deg_{G[U]}(u_i)$. `Close.nW_cap` (`Close.lean:33-60`) proves `(W.filter (G.Adj (u i))).card ≤ capV (bI G u) i` from `[Fintype V]`, `∀ v, G.degree v ≤ 9`, `Function.Injective u`, and `∀ i, u i ∉ W`.
- **`Close.cl9a_of` (`Close.lean:80-202`):** **All 8 fields of `Defs.Cl9A (bI G u) (fun i => (X i).card)` are derived soundly** from `SC G C`, `¬ cycleGraph 8 ⊑ G`, injective `u : Fin 7 → V` outside `W`, `X i ⊆ N^C_W(u i)`, and `hN` (discharged by `nW_cap`). SL bounds avoid `Nat`-subtraction truncation by stating `r + 2 ≤ n s` and `r + 2 ≤ n t` (`Defs.lean:24,30,41,46,51`; `Close.cn_ge`, `Close.lean:69-72`).
- **Table verification (`T0.lean` L0..L70 and `T1.lean` L71..L140, `gen/emit0a.py`):**
  Independent Python verification across all 141 leaves in `T0.lean` + `T1.lean` (including all first 40 leaves of `T0.lean`) confirms **0 discrepancies**:
  - Every `Bm0..Bm140` is symmetric with diagonal `1` and matches `exp05/orbits141.json[k]['GU_edges']` exactly; `capV Bm_k` matches `orbits141.json[k]['cap']` for all 141 orbits.
  - Every `L0..L140` states exact hypotheses `(h0 : m[0] ≤ n 0) ... (h6 : m[6] ≤ n 6)` matching `orbits141.json[k]['m']` and `GATE0A.md`, and closes `False` via the exact rule cited in `GATE0A.md` (`H.p50`: 35, `H.p51e`: 37, `H.p51m`: 9, `H.p52`: 19 [total `P5_Pair` = 100]; `H.k13p`: 17; `H.p3w`: 12; `H.p54`: 11; `H.p4e`: 1).
- **[INFO] `K4D9A/Ax.lean:16-18`:** Axiom check prints only 3 sample leaves (`L0`, `L44`, `L140`), though `build_A2.log` compiles both `T0` and `T1` and all leaves use only `by decide` / `by omega`. (Dead helper `conn_ok` in `gen/emit0a.py:59-60` and unused macro `ndm` in `Close.lean:77` have no soundness effect.)

---
## (3) Gate 0B Soundness (`K4D9B/{SCCut,SCD,SCB,QHN,QH25,Att}.lean`, `K4D9P/WF.lean`, `K4D9Z/{Chk,Root}.lean`)

### 3.1 `SC-cut` (`SCCut.lean:21-115`, `SCD.lean:14-32`, `SCB.lean:24-119`)
- **Cross 2-matching (`SCCut.cross2`, `SCCut.lean:80-98`) and `sc_cut` (`101-115`):** **Mathematically sound and exact.**
  - `Tau2 C A` (`SCCut.lean:62-63`: `∀ x, ∃ a ∈ A, ∃ a' ∈ A, C.Adj a a' ∧ a ≠ x ∧ a' ≠ x`) guarantees a `C`-edge inside `A` avoiding any vertex `x` (which simultaneously proves `A` has an edge, `τ(C[A]) ≥ 2`, and `A` is nonempty via arbitrary `x0 : V`). Notice `GATE0B.md:20`'s "no isolated vertices" condition is unnecessary in `cross2` (cross edges always land on endpoints of `C`-edges inside `A`/`B`) and is automatically enforced by `CompP` anyway.
  - `cross` (`SCCut.lean:65-77`) uses `Disjoint A B` to rule out all 4 shared-vertex disjuncts of `SC G C`, yielding a `G`-edge between `{a, a'} ⊆ A` and `{b, b'} ⊆ B`. `cross2` constructs `(p0, q0)`, forces a second cross edge `(p1, q1)` with `p1 ≠ p0` via `tA p0`, and if `q1 = q0` forces `(p2, q2)` with `q2 ≠ q0` via `tB q0`, pairing `(p2, q2)` with whichever of `(p0, q0), (p1, q0)` avoids `p2`.
  - `sc_cut` concatenates `pA` (`p0 → p1` in `A`, length `jA`) and `pB` (`q1 → q0` in `B`, length `jB`) with `jA + jB = 8`. Since `p0 ≠ p1` and `q0 ≠ q1`, necessarily `2 ≤ jA, jB ≤ 6`; `Disjoint A B` gives `(pA ++ pB).Nodup`, `walkL_append` uses `G.Adj p1 q1`, and `c8_of_list` closes the cycle with `G.Adj q0 p0`.
- **Both orientations in `scOK` (`SCD.lean:25-32`, `SCB.lean:102-119`):** **Yes.**
  `compB` quantifies over all ordered pairs `(a1, a2) ∈ Am × Am` (`a1 ≠ a2`) and `(b1, b2) ∈ Bm × Bm` (`b1 ≠ b2`), requiring `p ∈ pA` with `head? = some a1 ∧ getLast? = some a2` and `q ∈ pB` with `head? = some b2 ∧ getLast? = some b1` and `p.length + q.length == 8`. This checks both orientations of every pair as required by `CompP`. (`emitsc.py:21-26` emits every path in both orientations so `compB` succeeds.)
- **`e`-embedding hypothesis in `scOK_sound` (`SCB.lean:81-83`):** **Yes (even stronger than induced isomorphism).**
  `scOK_sound` only requires `he : ∀ x < N, ∀ y < N, e x = e y → x = y` and one-way edge preservation `hA : ∀ x < N, ∀ y < N, has A x y = true → C.Adj (e x) (e y)`. Any `N`-vertex subgraph (in particular any induced subgraph `H[S]` or disjoint union such as `[4,1]` `9v + K3`) isomorphic to a supergraph of `A` supplies `he` and `hA`. `tau_of` (`SCB.lean:43-64`) handles both `x ∈ e(S)` (using the `t` entry matching `v`) and `x ∉ e(S)` (using any entry of nonempty `t`). Note `tauB` (`SCD.lean:21-23`) omits `x.2.1 != x.2.2`, which is safe because `hA` maps `has A x y = true` to `C.Adj (e x) (e y)` in loopless `SimpleGraph C` (and all graphs in `b0data.pkl` are verified loopless).

### 3.2 `Deg9SatEdge` (`SCCut.lean:119-162`, `SCD.lean:36-50`, `SCB.lean:125-145`)
- **Graph lemmas (`deg9_nbrs`, `deg9_noC`, `deg9_p7`):** **All three are sound and exact.**
  - `deg9_nbrs` (`SCCut.lean:120-132`): `Δ(G) ≤ 9` + `≥ 9` `C`-neighbours in `Q` (with `C ≤ G`) forces every `G`-neighbour of `h` into `Q`.
  - `deg9_noC` (`SCCut.lean:135-148`): a `C`-edge `h0 h1` inside `Q` whose endpoints have all `G`-neighbours in `Q` forbids *every* `C`-edge `x w` with `x ∉ Q` and `w ∉ Q` — forbidding both outside edges `x_i w` (`w ∉ U ∪ Q`) and the internal `U`-edge `x_0 x_1 ∈ C`!
  - `deg9_p7` (`SCCut.lean:151-162`): `x ∉ Q` adjacent in `G` to endpoints `a, b` of a 7-vertex path `p` inside `Q` gives a `C_8` (`x :: p`, automatically `Nodup` since `x ∉ Q`).
- **Complement mask `2 ^ N - 1 - maskOf S9` (`SCD.lean:44-50`, `SCB.lean:125-144`):** **Exact.**
  `deg9OK` enforces `S9.all (fun v => decide (v < N) && degA N A v == 9)` (and `nodupB S9`). Because every `v ∈ S9` has `v < N`, `maskOf S9` is a submask of `2 ^ N - 1`, so `Nat` subtraction `2 ^ N - 1 - maskOf S9` incurs no borrows and equals the exact bitmask of `{v < N | v ∉ S9}`. `aboundM_sound` (`SCB.lean:125-131`) soundly proves `popc N S ≤ a` for every `FreeS N g` subset `S < 2 ^ N` satisfying `(S &&& M) = S`.
- **Threshold `43 - (if e ≤ 25 then 0 else 1) - e` (`SCD.lean:49`, `SCB.lean:136`):** **Exact (and conservative at `e ≥ 26`).**
  In Cell `(2,5)`, `|C| = C_in + n_0 + n_1 + e`. If `C_in = 1`, then `x_0 ~_G x_1` forces `n_0, n_1 ≤ 8`, so `|C| ≤ 1 + 8 + 8 + e = 17 + e ≤ 42` for all `e ≤ 25`. Thus `|C| ≥ 43` forces `C_in = 0` at `e ≤ 25` (`n_0 + n_1 ≥ 43 - e`) and `C_in ≤ 1` at `e ≥ 26` (`n_0 + n_1 ≥ 42 - e`). Moreover, under `deg9_noC`, `C_in = 0` actually holds even for `e ≥ 26`, so `43 - [e > 25] - e` is strictly safe (and `Nat` subtraction saturates at `0` for `e ≥ 42`, never falsely accepting).
- **[INFO] `K4D9B/SCB.lean:133-137` — `Inv g A 0` vs exact equality `g = has A` in `deg9OK_sound`:**
  `deg9OK_sound` assumes only `hI : Inv g A 0` (`A` subgraph of `g`), which suffices for `aboundM_sound` (`FreeS` is downward-monotone in `g`), while its `ecount N A = e` and `degA N A v = 9` conclusions explicitly refer to `A` (not `g`). This is completely sound as stated; the Cell `(2,5)` bridge must supply exact equality `∀ x < N, ∀ y < N, g x y = has A x y` (from the canonicalisation `.iso` leaf) so that `e(H[Q]) = ecount N A = e` (preventing a supergraph `g ⊃ A` with `e(g) > e` from using the wrong threshold). The bridge will also need a small helper equating `(S &&& (2 ^ N - 1 - maskOf S9)) = S` with `∀ v ∈ S9, S.testBit v = false`.

### 3.3 `QHN` and `QH25` (`QHN.lean`, `QH25.lean` vs `K4D10Z/Sound.lean`)
- **Faithfulness of the `N`-generalisation (`QHN.lean:1-330`):** **Exact.**
  A full `diff -u` against `K4D10Z/Sound.lean` confirms a verbatim `9 ↦ N`, `512 ↦ 2 ^ N` generalisation with `hN16 : N ≤ 16` added in `masks_sound` (`QHN.lean:77`) and `adm_fin` (`QHN.lean:286`) — the exact two sites invoking `Inv g A F` (which uses stride-16 bit indices `16 * x + y`). `pathOK`, `masks`, `Rsound`, `popc`, `noself`, `freeB`, `FreeS`, `abound`, `abound_sound`, `Cov`, `No6`, `AdmS`, `indOK`, `nd`, `nd_sound`, and `adm_fin` all preserve exact semantics.
- **`QH25.qhOK` / `qhOK_sound` (`QH25.lean:16-28`):** **Sound.**
  Checks `R7 == masks N w7`, `R6 == masks N w6`, `pathOK` on `w7` (7v) and `w6` (6v), `noself` on both, `abound N R7 a`, and `nd N A R7 R6 (fun _ _ => false) N 0 0 0 0`. `qhOK_sound` soundly derives `(∀ S < 2^N, FreeS N g S → popc N S ≤ a) ∧ (∀ S T, AdmS N g S T → False)` for `N ≤ 16` and `Inv g A 0`. (Note that `¬ AdmS` also kills `x_0 x_1 ∈ C`, since `x_0 x_1 ∈ C` yields an admissible pair `(N_G(x_0) ∩ Q, N_G(x_1) ∩ Q)`!)
- **[MINOR] `K4D9B/QH25.lean:16-18` & `gen0b/emitqh.py:19-20` — `qhOK` omits `ecount` and `2 * a < 43 - [e > 25] - e`:**
  Unlike `deg9OK`, `qhOK` does not check `ecount N A == e` or `2 * a < 43 - [e > 25] - e` inside the Bool leaf; `e` appears only in the comment in `Q0..Q2.lean`. Although `emitqh.py:15` verifies both in Python via `gate0b.verify_qh25_cert` (and our audit confirmed all 14 emitted leaves have `e = 25` and `a ∈ {3, 5}`, giving `2 * a ≤ 10 < 18`), the Cell `(2,5)` bridge will need to prove `ecount 11 A = 25` separately (trivial by `decide` on the concrete `A`).

### 3.4 Attachment checker (`Att.lean`, `K4D9Z/{Chk,Root}.lean`, `K4D9P/WF.lean`)
- **`Att.lean` semantics (`Att.lean:17-58`):** **Matches `GATE0B` attachment semantics.**
  - `c8B m A c` (`Att.lean:25`): `witOK m A c && has A (c.getD 0 0) (c.getD 1 0)` adds the missing closing edge `(c[0], c[1])` to `ChordSound.witOK` (which checks `c[1]-c[2]-...-c[7]-c[0]`), checking all 8 cyclic edges and 8 distinct vertices `< m`. `c8B_sound` (`Att.lean:41-57`) proves `¬ C8free m g` from `m ≤ 16` and `Inv g A 0`.
  - `.deg v` (`Att.lean:37`): checks `v < n + 1` and `9 < deg (n + 1) (child n P Nb) v`. Note that `K4D10S.CS.deg` (`ChordSound.lean:22`) does not filter `w != v` (unlike `SCD.degA`). This remains sound for any loopless `g` with `Inv g (child n P Nb) 0` (since a loop in `child` would make `Inv` false), and every parent in `b0data.pkl` is verified loopless with `Nb ⊆ 0..n-1`; however, using `degA` would be defensively cleaner if `.deg` is evaluated in isolation.
  - `.d7 s` (`Att.lean:27-29, 38`): checks 7 distinct vertices `< n + 1` with `≥ 18` pairs `i < j` having `has (child n P Nb) (s[i]) (s[j]) = true`. Exact match to GATE0B dense-7 semantics (and `K4D9Z.ec7f`).
  - `isoB m A T p` (`Att.lean:31-33`): checks `p.length == m`, `nodupB p`, `p.all (· < m)` (bijection on `0..m-1`), and `has A i j == has T (p[i]) (p[j])` for *all* ordered `(i, j) ∈ [0..m-1]^2` — checking isomorphism in **both** directions (strictly stronger than `gate0b.verify_iso`, which checks `i < j` only).
- **`K4D9Z/Chk.lean` & `K4D9Z/Root.lean`:** Port of `K4D10Z.Chk` to `38 ≤ degsum g` (`e ≥ 19`) with `.qh` removed and `.dense7` added (`Chk.lean:30-31, 39, 80, 236-247`); `chk_sound` is sound (`ec7f` is monotone under `Inv g A F`, contradicting `Hyps.nod7 : ec7f g c ≤ 17`).
- **`K4D9P/WF.lean` (`WF.lean:16-31`):** **Sound and verified.**
  `wfB` checks every `p ∈ cq` satisfies `p.1 < q ∧ p.2 < q ∧ p.1 ≠ p.2` (discharging `Hyp.cqlt` and ensuring `adjQ cq a a = false` so `Hyp.cQ` does not contradict looplessness of `C`) and checks `dF F v == |{w < 4 | w ≠ v ∧ isF F v w}|` for all `v < 4` (discharging `Hyp.Fdeg`). Independent Python audit confirmed `wfX1`, `wfX2`, `wfX3`, `wfK25` match `gen/{heavy,heavy2,heavy3,k25}.json` identically (all 4 also satisfy `m_i ≤ capU F i`, and `wfK25`/`wfX3` use 0 axioms per `build_B7.log`).

---
## (4) Generators & Leaf Verification (`gen/emit0a.py`, `gen0b/{emitqh,emitsc,emitd9,emitatt}.py`)

Independent Python verification against `exp05/orbits141.json` and `lean_probe/gen0b/b0data.pkl` confirmed:
- Every graph literal in `bank9_reps` (397), `bank10_reps` (307), `bank11_reps` (155) is clean (symmetric, loopless, all set bits strictly `< N`).
- Every checked-in leaf module matches its source data with **0 mismatches**:
  - `K4D9A/T/T0..T1.lean`: `141 / 141` orbits.
  - `K4D9B/Q/Q0..Q2.lean`: `14 / 14` `qh25`-only 11v classes (`e = 25`, `a ∈ {3, 5}`).
  - `K4D9B/D/All.lean`: `30 / 30` 11v `Deg9SatEdge` classes (`27` `deg9_sat_also_qh` + all `3` named survivors `d113`, `d121`, `d128` matching degree sequences `[9,9,9,3^7,2]`, `[9,9,9,4,3^6,1]`, `[9,9,8,3^8]`).
  - `K4D9B/S/H11.lean` (`25 / 111` heaviest `close11` SC-cut) and `K4D9B/S/H10.lean` (`25 / 166` heaviest `sc10` SC-cut): all 50 leaves match `b0data.pkl` and pass `verify_sc_cut_cert` + both-orientation path checks.
  - `K4D9B/A/H10.lean` (`100 / 129` certs of viable 9v parent `367`) and `K4D9B/A/H11.lean` (`100 / 176` certs of viable 10v parent `126`, including `d = 0` leaf `a0`): `P` (`bank[viable[pidx]]`) and all `t<idx>` (`bank_next[t]`) match `b0data.pkl` exactly and pass full verification.

### Emitter-by-emitter audit & defects

| Emitter | Verifies with `gate0b.py` before emitting? | Could emit weaker/wrong leaf (`N`, graph literal, index)? | Findings |
|---|---|---|---|
| `gen/emit0a.py` | Independent assertions against `orbits141.json` + `GATE0A.md` (checks `F_id`, `m`, `cap`, `nd`, `adj`, `r`, inequalities). | Lean checks the proof against `Bm_k` & `m_i ≤ n i`; `141/141` statements verified against `orbits141.json`. | Dead helper `conn_ok` (`emit0a.py:59-60`) [INFO]. |
| `gen0b/emitqh.py` | **Yes** (`emitqh.py:15`: `assert gate0b.verify_qh25_cert(11, A, cert)`). | Hardcodes `N = 11`, `bank11_reps[idx]`. Emitted `qhOK` omits `ecount` / `2*a < min_need` (see §3.3). | `qhOK` omits `e` check [MINOR]. Only emits 11v `qh25`, not 10v `close10_e25`. |
| `gen0b/emitsc.py` | **Yes** (`emitsc.py:29`: `assert G.verify_sc_cut_cert(n, A, c)`). | Maps `close11→11`, `sc10→10`, `else→9` (typo hazard!). Emits both path orientations. | **Stale `public import K4D9B.SCB` (`emitsc.py:17`) [MAJOR]!** Silent `else:` fallback to `sc9` (`emitsc.py:13`) [MINOR]. Probe-only `items[:per]`, no `part41` (`n = 12`). |
| `gen0b/emitd9.py` | **Yes** (`emitd9.py:16`: `assert G.verify_deg9_sat_cert(n, A, c)`). | Hardcodes `n = 11`, `bank11_reps[idx]`. All 30 leaves verified. | **Stale `public import K4D9B.SCB` (`emitd9.py:10`) [MAJOR]!** Does not yet emit 10v `close10_e25` (1 leaf). |
| `gen0b/emitatt.py` | **Partial** (`emitatt.py:28-40`): calls `G.verify_dense7` and `G.verify_iso`, but uses custom inline asserts for `.c8` and `.deg_gt`, and does not call `G.verify_attach_step`. | Parent/target indexing (`bank{step}_reps[viable{step}_indices[pidx]]`, `bank{step+1}_reps[t]`, `emitatt.py:12-13`) is exact. Emits standalone chunk leaves without exhaustiveness proof across `Nb` or shared bank defs. | Partial verification & bare `else:` (`emitatt.py:28-40`) [MINOR]. |

### Specific generator & audit findings
- **[MAJOR] `lean_probe/gen0b/emitsc.py:17` and `lean_probe/gen0b/emitd9.py:10` — Generator import drift (`K4D9B.SCB` vs `K4D9B.SCD`):**
  Both emitters still write `public import K4D9B.SCB` (which pulls in Mathlib via `SCCut` $\to$ `K4D10M.SL`), whereas the checked-in `S/H11.lean:3`, `S/H10.lean:3`, and `D/All.lean:3` were manually switched to `public import K4D9B.SCD` (core Lean, no Mathlib) after `K4D9B.S.H11` exceeded the 1,000 MiB VmHWM cap (`build_B4.log`: `rc=99`, `1,069 MiB` vs `build_B6.log`: `rc=0`, `575 MiB` with `SCD`). This does **not** affect the mathematical soundness of the compiled Lean files, but re-running `emitsc.py` or `emitd9.py` during the full build without fixing this line will regenerate Mathlib-importing leaf modules and trip the memory cap on heavy 11v SC-cut modules.
- **[MINOR] `lean_probe/gen0b/emitatt.py:28-40` — Partial verification instead of `gate0b.verify_attach_step`:**
  Inline `.c8` check (`emitatt.py:30`) omits `0 <= x < n + 1` (caught by Lean `c8B`); inline `.deg_gt` check (`emitatt.py:33`) omits `0 <= v < n + 1` and `w != v` (`v < n + 1` caught by Lean `attOK`); `.iso` uses bare `else:` (`emitatt.py:38`) instead of `elif kind == 'iso':`; and `emitatt.py` does not verify per-parent attachment exhaustiveness (`d ∈ [max(0, emin_next - e(P))..3]`).
- **[MINOR] `lean_probe/gen0b/emitsc.py:13` — Silent `else:` fallback to `sc9`:**
  Any unknown `SRC` argument (e.g. a typo `'sc11'` or `'part41'`) silently emits `n = 9, bank9_reps, sc9_certs` instead of failing loudly. (Also `emitsc.py:36` has a harmless no-op `.replace('), (', '), (')`.)
- **[MINOR] `lean_probe/src/K4D9B/Ax.lean:3-31` and `lean_probe/src/K4D9A/Ax.lean:16-18` — Partial axiom-audit coverage:**
  `K4D9B.Ax` does not import `K4D9B.Q.Q1`, `K4D9B.Q.Q2`, `K4D9B.S.H10`, or `K4D9Z.{Chk,Root}`, and both `Ax` modules print axioms only for representative sample leaves (`L0/L44/L140`, `s1`, `d99`, `q0`, `a0`). All build logs (`build_A2.log`, `build_B2.log`, `build_B6.log`, `build_B7.log`, `build_Z1.log`) confirm `rc=0` and standard axioms only.

---

## (5) Gaps: What Is NOT Yet Proved for a Full $\Delta = 9$ ($|C| \le 42$) Theorem

This checklist distinguishes what is already proved in `lean_probe` from everything still needed to assemble the full $\Delta = 9$ theorem:

### 5.1 Global decomposition, ladder & other cells
1. **Tutte–Berge + global dispatch (`|C| ≥ 43 ⇒ |U| + T ≤ 7`):** Port of `K4D10M.Main` / `Tutte` to $\Delta = 9$, plus dense-free ladder $U_{c,9}(1..13)$ (via `K4D10M.K7.k7c` and `K4D10Y.Q8`/`HamCert`), and cell `|U| = 0` (`e(H) ≤ U_{c,9}(15) = 41 < 43` via `SCCyc(9..15)`).
2. **Cells `(3,4)`, `(4,3)`, `(5,2)`, `(6,1)`:**
   - `(4,3)`: `K4D9P` checker + `check43_sound` + `not_hyp_of_rec6` + `WF` exist and are proved for probe vectors `X1, X2, K25` (plus synthetic `X3`), **missing**: all remaining real `(4,3)` vector certificates + their `WF` checks + the `(4,3)` cell/orbit enumeration bridge (and finishing post-replacement `X2`/`X3` rebuilds noted in `GATE0C.md:62-65`).
   - `(3,4)`: no real `(3,4)` vector certificates, no `(3,4)` cell bridge, and `q ∈ {9, 10}` E6 `.fullD` pipeline not yet run on real `(3,4)` vectors.
   - `(5,2)` and `(6,1)`: not yet ported/generated to $\Delta = 9$.

### 5.2 Gate 0A / Cell `(7, 0)` gaps
3. **Cell `(7, 0)` counting & setup bridge:** Proving from `|U| = 7`, `H - U` edgeless, `|C| ≥ 43`, `Δ ≤ 9` that `e(G[U]) + ∑ |X_i| ≥ 43` and `|X_i| ≤ capV (bI G u) i`.
4. **`w70d` + `ext7` (+ `K4PCap` or 234-orbit `K13P`) enumeration & orbit-reduction tree:** `K4D9A/T/T0..T1.lean` only closes the 141 `orbits141.json` leaves. None of the upstream `(7, 0)` case-split / `w70d` degree-vector tree / `ext7` filter / `Aut(F)` relabelling bridge mapping every `(7, 0)` counterexample into `Bm0..Bm140` (or `Bm0..Bm113` via `g`-monotonicity, or the 234 `ext7`-open orbits if dropping `K4PCap`) is formalized in Lean yet.
5. **Dispatch glue:** Connecting the orbit-reduction output `(u : Fin 7 → V, bI G u = Bm_k, m_i ≤ |X_i|)` to `Close.cl9a_of` + `T.L0..L140`.

### 5.3 Gate 0B / Cells `(2, 5)` and `(1, 6)` gaps
6. **Stage 0 `SCCyc(9..15)` + `No2ConnMinDeg4`:** Neither the `SCCyc` strong-clique 4-clause checker/soundness (`forb`/`unit`/`contra`/`branch`) nor the 7 certificates (`15` leaves) nor the Dirac bridge `No2ConnMinDeg4` (`8 ≤ |S| ≤ 15`) are in Lean yet.
7. **Theorem `DeltaLe3` (`δ(H[S]) ≤ 3` for `n ∈ {9, 10, 11}`):** Not yet formalized in Lean; essential to prove that `9v → 10v → 11v` degree-$\le 3$ attachment does not miss the `1 / 9 / 117` $\delta \ge 4$ graphs.
8. **Stage 1 `9v e ≥ 19` base tree:** `K4D9Z.{Chk,Root}` exist, **missing**:
   - Port of `K4D10Z.Norm` to `K4D9Z.Hyps` (discharging `nod7` from `K4D10M.K7.k7c`).
   - Generation and build of all `120` root trees (`37,960` leaves, `~725` `gen9lean` modules + combine modules) yielding the `1,858` labelled survivors.
9. **Stage 2 `9v` canonicalisation, hereditary `SC-cut`, and `[4,1]`:**
   - `.iso` canonicalisation certificates for all `1,858` labelled 9v survivors $\to$ `397` canonical 9v reps (`bank9`).
   - All `13` 9v `sc9_certs` leaves and the `1` 12v `[4,1]` `part41_certs` leaf (`9v e = 22 + K3`).
10. **Stage 3 & 4 `Att.lean` soundness, exhaustiveness, and remaining attachment leaves:**
    - **Missing `Att.lean` soundness proofs:** Only `c8B_sound` is proved; still missing soundness lemmas for `.deg` (`deg > 9 ⇒ Δ > 9`), `.d7` (`ec7 ≥ 18 ⇒ ¬ dense7-free`), `.iso` (`isoB ⇒` graph isomorphism preserving all hereditary properties), and `child_inv` (deleting a degree-$\le 3$ vertex yields `child n P Nb`).
    - **Exhaustiveness of attachments:** No Lean checker/theorem proving that the chunks for each viable parent `P` exhaust *every* subset `Nb ⊆ {0..n-1}` of size `max(0, emin_next - e(P))..3` (including `d = 0`), nor a shared `bank9`/`bank10`/`bank11` registry stitching `P` and `t<idx>` across chunk modules.
    - **Remaining attachment leaves:** Only `100 / 34,687` (`9v → 10v`) and `100 / 18,051` (`10v → 11v`) probe leaves are built; `34,587` and `17,951` leaves remain.
11. **Remaining `SC-cut` and `10v e = 25` closure leaves:**
    - `141 / 166` remaining `sc10` leaves (`S/H10` has 25).
    - `86 / 111` remaining `close11` SC-cut leaves (`S/H11` has 25).
    - The `1` `close10_e25` leaf (sole viable 10v `e = 25` class).
12. **Pure-math Cell `(1, 6)` and Cell `(2, 5)` lemmas:**
    - `(1,6)-A` (`[3,3]`), `(1,6)-C` (`U_sc(11) ≤ 26 ⇒ U_sc(12) ≤ 30 ⇒ U_sc(13) ≤ 33`, incl. cut-vertex splits `7+6`, `8+6`, `7+7`), and `(2,5)-A` (`[3,2]`: `K6+K5` and `7v+5v`).
13. **Graph-to-Bool bridges & final `Cell25` / `Cell16` assembly:**
    - Bridge from a Cell `(2,5)` graph `(G, C, Q, U)` to `QHN.{Inv,FreeS,AdmS,popc}`, plus `ecount 11 A = 25` for the 14 `QH25` leaves (`Q0..Q2.lean`), deriving `|C| ≤ 42`.
    - Bridge combining `deg9_nbrs`/`deg9_noC`/`deg9_p7` (`SCCut.lean`) + `deg9OK_sound` (`SCB.lean`) + mask-characterisation lemma `(S &&& (2^N - 1 - maskOf S9)) = S ↔ ∀ v ∈ S9, S.testBit v = false` + exact `g = has A` transfer (`ecount`/`degA`) to derive `|C| ≤ 42`.
    - Bridge connecting `scOK_sound` to `bank9`/`bank10`/`bank11`/`part41`, proving `U_sc(11) ≤ 26` (no `e ≥ 27` survivors after `10v → 11v` + `DeltaLe3`), and final `Cell25` / `Cell16` partition dispatch.

---

## Summary of Classified Findings

| Severity | Count | Locations |
|---|---:|---|
| **BLOCKING** | **0** | — |
| **MAJOR** | **1** | `lean_probe/gen0b/emitsc.py:17`, `lean_probe/gen0b/emitd9.py:10` (stale `public import K4D9B.SCB` instead of `K4D9B.SCD`; non-soundness generator drift that blows the 1,000 MiB VmHWM cap on heavy 11v SC-cut chunks per `build_B4.log` vs `build_B6.log`). |
| **MINOR** | **4** | `K4D9B/QH25.lean:16-18` & `gen0b/emitqh.py:19-20` (`qhOK` omits `ecount` / `2*a < min_need`); `gen0b/emitatt.py:28-40` (partial inline checks instead of `verify_attach_step`, bare `else:`, and `Att.lean:37` uses `CS.deg` without `w != v`); `gen0b/emitsc.py:13` (silent `else:` fallback to `sc9`); `K4D9B/Ax.lean:3-31` & `K4D9A/Ax.lean:16-18` (partial axiom-audit imports/sample leaves). |
| **INFO** | **4** | `K4D9A/Rules.lean:11-13,111-157` (dropped `P3W` sum condition is genuinely implied); `K4D9A/Paths.lean` vs `Defs.lean` (general oracle vs 0/1/2-SL specializations); `K4D9B/SCB.lean:133-137` (`deg9OK_sound` takes `Inv` subgraph, bridge needs exact `g = has A` for `ecount`/`degA`); dead helpers (`emit0a.py:59-60`, `Close.lean:77`, `emitsc.py:36`). |

Lean review 2: PASS (0 BLOCKING; all K4D9A/K4D9B/K4D9Z/K4D9P.WF Lean theorems mathematically sound and non-vacuous; 1 MAJOR non-soundness generator import drift in emitsc.py/emitd9.py; full-theorem bridges, remaining leaves, and trees listed in §5 pending)

