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
*(Sections (3)–(5) to be appended incrementally.)*
