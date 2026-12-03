Neon review of K4D9P CertX/R6B/R6; not a proof; native review pending

# Adversarial Lean Review: K4D9P CertX / R6B / R6 (k = 4, Δ = 9)

Scope reviewed:
- Docs: `k4d9/GATE0C.md`, `k4d9/lean_probe/README.md`
- Core & graph-soundness Lean files: `k4d9/lean_probe/src/K4D9P/{Check,CtxT,Cert,CertX,R6B,R6,PathSpec,TabSpec,UpSpec,UPathG,UPathS,Bits,World,R1,W,Count,Sound,AxX,AxR6}.lean` and `k4d9/lean_probe/src/K4D10M/{Cyc8,SL}.lean`
- Δ = 10 comparison originals: `k4d10/lean/src/K4D10G/*.lean`
- Certificates & generators (audited in §§4–5 below): `K4D9P/K25/*`, `K4D9P/X1/*`, `K4D9P/X2/*`, `K4D9P/X3/*`, `gen/{ctx,emitX,emit6}.py`, `gen/{k25,heavy,heavy2,heavy3}.json`

---

## (1) Hypothesis Audit & K4D10G → K4D9P Diff

### 1.1 Audit of `Hyp` (`World.lean:31-43`)

`Hyp G C uu e q cq F m` asserts:
- `sc : SC G C` (`K4D10M/SL.lean:18-20`): $C \le G$ and any two $C$-edges share an endpoint or have a $G$-edge between them. Matches the paper-level strong-clique hypothesis exactly.
- `free : ¬ cycleGraph 8 ⊑ G`: $G$ has no $C_8$ subgraph (`K4D10M/Cyc8.lean`, `SL.lean:23-29`). Matches.
- `deg : ∀ v, G.degree v ≤ 9`: $\Delta(G) \le 9$ (ported from `≤ 10`). Matches.
- `uinj`, `einj`, `ue`: $U = \{u_0,\dots,u_3\}$ has 4 distinct vertices, $Q = \{e_0,\dots,e_{q-1}\}$ has $q$ distinct vertices, and $U \cap Q = \emptyset$. All indices are guarded (`< 4`, `< q`), so out-of-range values of `uu`/`e` are unconstrained; `uu 0` also witnesses nonemptiness of `V` without extra assumptions.
- `gU`: for distinct $x, y < 4$, `G.Adj (uu x) (uu y) ↔ isF F x y = false`, i.e. $G[U] = K_4 - F$. Both directions are used (non-edges in $F$ feed `XS_sl` via `SL`; edges outside $F$ feed `upath_G`) and match the paper-level $(4,3)$ cell decomposition.
- `cQ`: for $a, b < q$, `C.Adj (e a) (e b) ↔ adjQ cq a b = true`, i.e. $C[Q] = cq$. No constraint is placed on $G[Q]$ beyond $C \le G$. (In fact, every proof in `K4D9P` uses only the `←` direction `(H.cQ ...).2`, while `K4D10G/QGlue.lean` shows how restricting $C$ inside $Q$ recovers `↔` from any spanning subgraph of $C[Q]$.)
- `nbig`: for $x < 4$, `m.getD x 0 ≤ ((C.neighborFinset (uu x)) \ Uset uu).card`, i.e. $n_x = |N^C(u_x) \setminus U| \ge m_x$. Matches.

Findings on `Hyp`:
- **[MINOR] `World.lean:40-42` — Static parameter well-formedness (`cqlt`, `Fdeg`, and looplessness implied by `cQ`) is bundled inside `Hyp`**:
  `cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q` and `Fdeg : ∀ v < 4, dF F v = ((List.range 4).filter fun w => w != v && isF F v w).length` do not depend on `G, C, uu, e` at all, and `cQ` with `↔` is unsatisfiable for any `SimpleGraph` if `cq` contains a self-loop `(a, a)` with `a < q`. If a concrete certificate statement (`¬ Hyp ... q cq F m`) ever passed a malformed `F` (duplicate/reversed-duplicate edge, self-loop, or vertex `≥ 4`) or malformed `cq` (vertex `≥ q`, or self-loop), `¬ Hyp` would be **vacuously true** even though Lean accepts the theorem. In the paper-level bridge (cf. `K4D10G/Box.lean`, `QGlue.lean`), `Hyp` is only instantiated on canonical simple edge lists `F` and `cqOf qm`, so this does not break soundness for well-formed inputs, **provided** every concrete theorem's `(q, cq, F)` is verified to satisfy `cqlt`, looplessness of `cq`, and `Fdeg` (checked in §4 for `K25`, `X1`, `X2`, `X3`: all pass).
- **[INFO] `World.lean:40` — Only `←` of `cQ` is used in `K4D9P`**:
  `R1.lean:60`, `W.lean:158`, `Count.lean:62` only apply `(H.cQ ...).2`. Keeping `↔` matches `C[Q] = cq` in the paper statement (and is equivalent via subgraph restriction of $C$ inside $Q$ for loopless `cq`).

### 1.2 Full Diff: `K4D10G` → `K4D9P`

All 14 ported shared files in `K4D9P` (`Bits`, `Cert`, `Check`, `Count`, `CtxT`, `PathSpec`, `R1`, `Sound`, `TabSpec`, `UPathG`, `UPathS`, `UpSpec`, `W`, `World`) were diffed against `k4d10/lean/src/K4D10G/*.lean` modulo the namespace/import rename `K4D10G → K4D9P`, `K4D10C → K4D9C`.

Identical files (9): `Bits.lean`, `CtxT.lean`, `PathSpec.lean`, `R1.lean`, `TabSpec.lean`, `UPathG.lean`, `UPathS.lean`, `UpSpec.lean`, `W.lean`.

Changed constants (5 files, every change is `10 → 9`):
1. `Check.lean:38` (`capU`): `10 - (3 - dF F x)` → `9 - (3 - dF F x)` — correct ($\Delta - (3 - d_F(x))$).
2. `Check.lean:160` (`Ctx.wcheck`, `free`): `10 - popc 4 (lookup asg b) - getL c.degQ b` → `9 - ...` — correct.
3. `Check.lean:173` (`Ctx.recL`): `popc 4 la + getL c.degQ a ≤ 10` → `≤ 9` — correct.
4. `Cert.lean:34` (`cond`): `popc 4 la + getL c.degQ a ≤ 10` → `≤ 9` — correct.
5. `World.lean:25,35` (`HypU.deg`, `Hyp.deg`): `G.degree v ≤ 10` → `≤ 9` — correct.
6. `Count.lean:70,85,167` (`nbr_split`, `deg_ok`, `r5`): `10` → `9` — correct.
7. `Sound.lean:25,26` (`free_eq`): `10` → `9` — correct.

New files also consistently use `9` for $\Delta$: `CertX.lean:188` (`wD.free`), `R6B.lean:53` (`cap6`), `R6B.lean:61` (`recL6`), `R6.lean:134` (`fiber_cap`).

Unchanged constants verified NOT to be $\Delta$:
- Zero occurrences of literal `10` remain anywhere in `K4D9P/*.lean`.
- `Check.lean:85` (`List.range 9` in `upTab`) and `UpSpec.lean:166` (`k < 9`): upper bound on $U$-path vertex count $k \le 7 < 9$ (from $C_8$ length $8 + 1$), not $\Delta$. Correct to remain `9`.
- `Check.lean:41` (`- 2` in `cSL`), `Check.lean:30,121,124,125,127` (`8, 7, 6, 5`), `Check.lean:61` (`100` sentinel in `slack1`), `R6B.lean:52` (`1000` sentinel in `cap6`), `4` / `16` ($|U|=4$ and $2^4=16$): all independent of $\Delta$. Correct.

- **[INFO] `Check.lean:38,160,173`, `Cert.lean:34`, `World.lean:25,35`, `Count.lean:70,85,167`, `Sound.lean:25-26`**: Complete and exact Δ = 10 → 9 port; no missed `10` and no mis-edited `9`.

---

## (2) CertX Audit (`CertX.lean`)

All 6 non-skip constructors of `GX` (`.cap`, `.r2`, `.r2E`, `.full`, `.fullD`, `.node`) plus `.skip`, `wD_sound`, `chkX_sound`, `recL_consX`, and `check43_of_certX` were audited line-by-line against `Ctx.recL` and `Ctx.wcheck` (`Check.lean:157-173`).

1. **Invariant `invB` and monotonicity (`CertX.lean:262-403`)**:
   - `invB rest asg` asserts `rest.Nodup ∧ ∀ x ∈ rest, !assignedB asg x`.
   - `invB_cons` (`CertX.lean:383-399`) proves that stepping `(a :: rest, asg) ↦ (rest, (a, la) :: asg)` preserves `invB` and yields `assignedB asg a = false`, which gives `lookup asg a = 0` (`lookup_unassigned`) and `lookup ((a, la) :: asg) x = lookup asg x` for `x ≠ a` (`lookup_cons_ne`).
   - `cnt_mono_cons` (`CertX.lean:318-325`) and `bmask_mono_cons` (`CertX.lean:374-381`) follow cleanly: because `lookup asg a = 0` has no set bits, any previously set bit `mem (lookup asg b) v = true` must have `b ≠ a`, so prepending `(a, la)` cannot drop any bit of `cntU` or `c.bmask`.
   - `cnt_le_cons` (`CertX.lean:327-334`) proves `cntU c ((a, la) :: asg) u ≤ cntU c asg u + 1` using `List.nodup_range` (every `x ≠ a` keeps its lookup value, and `a` appears at most once in `List.range c.q`).
   - At the root, `check43_of_certX` (`CertX.lean:549-554`) requires `hnd : invB ord [] = true` as an explicit premise (satisfied for any `ord = orderQ c`, which is a permutation of `List.range c.q`), and does not weaken the conclusion `check43 q cq F m = false`.

2. **E6 cover-DFS `DF` and `.fullD` (`CertX.lean:95-258`)**:
   - `covD` (`CertX.lean:95-101`) branches over uncovered edges `unc c asg u` (`CertX.lean:137-138`), pruning branches with `mem B e.i` or `!c.hamfree (cur ||| 2 ^ e.i)`.
   - `adm_DF` (`CertX.lean:142-156`) via `covD_sound` (`CertX.lean:111-135`) proves that **every** `S ∈ c.adm asg u` contains a bit-submask `d ∈ DF c asg u` (`SubX d S`). Crucial checks:
     - `SubX` quantifies over all `i : Nat` (no `< c.q` gap).
     - `(S &&& B == 0) = true` forces `mem B i = false` for all bits of `S` (`mem_false_of_and_zero`), and `hamfree_subX` (`CertX.lean:59-69`) forces `c.hamfree (cur ||| 2 ^ e.i) = true` whenever `SubX (cur ||| 2 ^ e.i) S`, so the DFS cannot prune the branch following `S`.
     - If `unc c asg u = []`, `DF = [0]` and `SubX 0 S` holds.
   - `wD` (`CertX.lean:186-193`) uses `DF` strictly in universal refutation positions: `DF.isEmpty` implies `adm = []`; `DF.all (nW u * popc c.q d > free)` transfers to `minL ((adm u).map (popc c.q))` via `popc_sub` (handling the `adm = []` edge case explicitly at `CertX.lean:219-220`); and `DF u × DF v` pairwise incompatibility transfers to `adm u × adm v` via `compat_sub` (`CertX.lean:71-81`). `gate` (`CertX.lean:183-184`) is proved equivalent to the negation of the three guard `if`-clauses in `Ctx.wcheck` (`CertX.lean:247-251`).
   - `wD_sound` (`CertX.lean:195`) requires no invariant at all (`wD c asg = true → c.wcheck asg = false`).

3. **Each `GX` constructor in `chkX` (`CertX.lean:470-531`)**:
   - `.cap u` (only at `rest = []`): checks `u < 4 ∧ cntU c asg u > capU c.F u` → `wcheck_cap`. Sound.
   - `.r2 u a b` (only at `rest = []`): checks `r2ok` → `adm_nil` + `wcheck_r2`. Sound.
   - `.r2E u a b` (at any `rest`): checks `u < 4`, `m_u > cntU + rest.length`, `(a, b) ∈ c.cq`, `assignedB asg a`, `assignedB asg b`, `!mem (lookup asg a) u`, `!mem (lookup asg b) u`, and `a, b ∈ bmask`. Because `invB` forbids any `x ∈ rest` from being in `asg`, `assignedB` locks `a, b ∉ rest`, so `lookup asg a` and `lookup asg b` are invariant down to every leaf; `cnt_le_cons` guarantees `m_u > cntU` at the leaf; and `bmask_mono_cons` preserves `a, b ∈ bmask`. Sound (`r2E_sound`, `CertX.lean:427-451`).
   - `.full` (only at `rest = []`): `!c.wcheck asg`. Sound.
   - `.fullD` (only at `rest = []`): `wD c asg` → `wD_sound`. Sound.
   - `.node ch` (only at `a :: rest`): for every `la < 16`, requires `!cond ∨ capAny ((a, la)::asg) ∨ chkX ... (ch.getD la .skip)`. Early cap is proved sound via `capAny_sound` / `capE_sound` (`CertX.lean:407-425`) using `cnt_mono_cons` and `invB_cons`. Short `ch` defaults to `.skip` (`false`). Sound.
   - `.skip` and mismatched `(rest, t)` cases return `false`.
   - `recL_consX` (`CertX.lean:534-547`) mirrors `.node` cleanly for hierarchical combine modules.

- **[INFO] `CertX.lean:1-557`**: No soundness bugs or statement-level weaknesses found in `CertX`.

---

## (3) R6 Audit (`R6B.lean` & `R6.lean`)

1. **8-cycle construction in `selfOK` / `selfOK_c8` (`R6B.lean:29-46`, `R6.lean:37-96`)**:
   - `selfOK c S (a :: l) (b :: l2)` checks:
     - `walkB (adjQ c.cq) a l` and `walkB (adjQ c.cq) b l2` → `walkOK (adjQ cq)` (`walkB_ok`) → `vchain G.Adj` on `((a :: l).map e)` and `((b :: l2).map e)` via `qchain` (using `H.cQ` and `C ≤ G`).
     - `((a :: l) ++ (b :: l2)).Nodup` and all entries `< c.q` → by `H.einj`, all 6 Q-vertices in `((a :: l) ++ (b :: l2)).map e` are pairwise distinct (`hnd1`, `hnd2`, `hdis`).
     - `l.length + l2.length == 4`, so `|P1| + |P2| = (l.length + 1) + (l2.length + 1) = 6`. Including degenerate lengths `(1, 5)` or `(5, 1)` (where `a = lastOf a []`), the cyclic sequence `((a :: l).map e) ++ (t' :: ((b :: l2).map e ++ [t]))` has length `8`.
     - Distinctness of `t, t'` from each other and from the 6 Q-vertices: `t ≠ t'` (`hne`), and `t, t' ∈ NWC C uu e q u` implies `t, t' ∉ Qset e q` (`notQ_of_NWC`).
     - Cross-edges to `t, t'`: `mem S a`, `mem S (lastOf a l)`, `mem S b`, `mem S (lastOf b l2)` together with `Sub S (St G e q t)` and `Sub S (St G e q t')` give all 4 required `G`-adjacencies: `e (lastOf a l) ~ t'`, `t' ~ e b`, `e (lastOf b l2) ~ t`, and closing edge `t ~ e a`.
   - `c8_qpath_w` (`R1.lean:75-96`) → `c8_of_vchain` → `c8_list` → `c8_of_eight` constructs a genuine `cycleGraph 8 ⊑ G`, contradicting `H.free`. Completely sound.

2. **Spare bound and disjointness in `cap6` / `fiber_cap` (`R6B.lean:50-53`, `R6.lean:99-155`)**:
   - Branch 1 (`wit.any (fun w => w.1 == S && selfOK c S w.2.1 w.2.2)`): `wit` is untrusted; `selfOK` is verified on `S` before returning `1`, and `selfOK_c8` proves `W0.card ≤ 1`. Note `selfOK c 0 ... = false` (since `mem 0 a = false`), so `S = 0` can never falsely enter branch 1.
   - Branch 2 (`S == 0`): returns `1000`. In `fiber_cap` (`R6.lean:113-120`), every `t ∈ W0 ⊆ NWC C uu e q u` satisfies `G.Adj (uu u) t`, so `W0.card ≤ G.degree (uu u) ≤ 9 ≤ 1000`. Completely sound (no hidden bound on `|V|`).
   - Branch 3 (`S ≠ 0`, no self-conflict witness):
     - Because `S ∈ c.adm asg u`, we have `S < 2 ^ q` (`hSlt`). Combined with `S ≠ 0`, `Nat.exists_testBit_of_ne_zero` guarantees at least one bit `i < q` with `mem S i = true`, so the list passed to `minL` is provably nonempty (`hne`, `R6.lean:133-136`) — preventing the vacuous `minL [] = 0` trap.
     - For the minimizing `j < q` (`mem S j = true`), every `t ∈ W0` satisfies `G.Adj (e j) t` (`adjT_of_sub`) and `t ∉ Uset uu ∪ Qset e q` (`notU_of_NWC`, `notQ_of_NWC`), so `W0 ⊆ G.neighborFinset (e j) \ (Uset uu ∪ Qset e q)`.
     - Disjointness of `U`-, `Q`-, and `W`-neighbours of `e j` is established by `nbr_split` (`Count.lean:69-82`), which uses `UQ_disj H` (from `H.ue`) and `G.degree (e j) ≤ 9` (`H.deg`) to prove `(G.neighborFinset (e j) \ (Uset uu ∪ Qset e q)).card + popc 4 (lamN G uu e j) + degQb q cq j ≤ 9`. Hence `W0.card ≤ 9 - popc 4 (lamN G uu e j) - degQb q cq j` with no `Nat`-subtraction underflow. Completely sound.

3. **Quantification and fibre sum in `r6all` / `r6_true` / `recL6_true` / `not_hyp_of_rec6` (`R6B.lean:55-157`, `R6.lean:158-257`)**:
   - `r6all` quantifies over all `u ∈ List.range 4` (`u = 0, 1, 2, 3`) and compares `c.m.getD u 0 - cntW asg c.q u` (definitionally identical to `nW u` in `wcheck`, proved `≤ (NWC C uu e q u).card` by `nW_le` + `cnt_eq`) against `((c.adm asg u).map (cap6 c asg wit)).sum`.
   - `r6_true` uses `adm_sub` + `Classical.choose` to partition `NWC C uu e q u` into fibres indexed by `S ∈ (c.adm asg u).toFinset`, bounds each fibre by `fiber_cap`, and converts `Finset.sum` to `List.sum` via `List.sum_toFinset` using `((mkCtx q cq F m).adm asg u).Nodup` (`List.Nodup.filter _ List.nodup_range`).
   - `recL6_le` (`R6B.lean:64-81`) and `chkX6_sound` (`R6B.lean:102-138`) cleanly lift every CertX refutation (`.old t`) and early cap (`capAny`) to `recL6`, and `not_hyp_of_rec6` / `not_hyp_of_cert6` (`R6.lean:236-257`) tie `hc : mkCtx q cq F m = c` and `ho : orderQ c = ord` directly to `¬ Hyp G C uu e q cq F m`.

- **[INFO] `R6B.lean:56`**: `r6all` evaluates `c.adm asg u` (filtering `List.range (2 ^ c.q)`), which is completely sound and fine at `q = 7` (`K25`), though it would hit the same `2 ^ q` memory bottleneck if R6 were ever needed at `q ≥ 9` without an E6-style deduplicated cover list.
- **[INFO] `R6B.lean:1-159`, `R6.lean:1-260`**: No soundness bugs or statement-level weaknesses found in `R6B` or `R6`.

---

## (4) Certificate Audit (`K25`, `X1`, `X2`, `X3`)

### 4.1 Vector Fidelity & Parameter Well-Formedness

Every concrete certificate was checked programmatically against its JSON specification (`gen/{k25,heavy,heavy2,heavy3}.json`) and verified for non-vacuity of `Hyp` (`cqlt`, loopless/simple `cq`, simple `F` in `{0..3}`, `Fdeg`, and `m ≤ capU`):

| Cert | JSON file (`name`) | `q` | `m` (`capU`) | `Ctx.lean` `hctx`/`ctxLit`/`hord` match | `PtR*`/`Up` match | Final theorem matches JSON | Well-formed (`cqlt`, loopless, `Fdeg`, `m≤capU`) |
|---|---|---:|---|---|---|---|---|
| `K25` | `k25.json` (`C7_10_289_F12`) | 7 | `[6,8,8,8]` (`[6,8,8,8]`) | exact | exact | `K25/Final.lean:13` (`not_hyp`) | all `true` |
| `X1` | `heavy.json` (`C7_16_813_F17`) | 7 | `[5,8,5,8]` (`[9,8,9,8]`) | exact | exact | `X1/Comb1.lean:608` (`closed`) | all `true` |
| `X2` | `heavy2.json` (`D53_13_20_1_F18`) | 8 | `[3,9,9,9]` (`[9,9,9,9]`) | exact | exact | `X2/Comb1.lean:202` (`closed`) | all `true` |
| `X3` | `heavy3.json` (`Q10_K5K5`) | 10 | `[3,9,9,9]` (`[9,9,9,9]`) | exact | exact | `X3/Comb2.lean:1120` (`closed`) | all `true` |

Leaf counts extracted directly from `Part*.lean` match `GATE0C.md:43-46` exactly:
- `K25`: 1,422 leaves (`445 r2 / 812 r2E / 164 fullD / 0 full / 0 cap / 1 r6`), 22 `Part` + 1 `Comb` + 9 `Ctx` + `Final`.
- `X1`: 10,142 leaves (`2,240 r2 / 7,838 r2E / 64 fullD / 0 / 0 / 0`), 125 `Part` + 2 `Comb` + 9 `Ctx`.
- `X2`: 8,116 leaves (`6,912 r2 / 948 r2E / 256 fullD / 0 / 0 / 0`), 99 `Part` + 2 `Comb` + 10 `Ctx`.
- `X3`: 19,628 leaves (`7,161 r2 / 11,444 r2E / 1,023 fullD / 0 / 0 / 0`), 227 `Part` + 3 `Comb` + 12 `Ctx`.

### 4.2 Does `hctx : mkCtx … = ctxLit` Truly Tie `ctxLit` to the Vector?

Yes, with zero trust in Python:
- `mkCtx_eq` (`CtxT.lean:33-34`) and `ptab_eq` (`CtxT.lean:39`) hold by `rfl`, and `hrange` (`<Cert>/Ctx.lean`) holds by `rfl`.
- Each `hpt<a>` (`PtR<a>.lean:11`) proves `prow q cq a = <literal>` by `decide +kernel`, and `hup` (`Up.lean:11`) proves `upTab F m = <literal>` by `decide +kernel`.
- `hctx` (`K25/Ctx.lean:27-29`, `X1/Ctx.lean:25-27`, `X2/Ctx.lean:26-28`, `X3/Ctx.lean:28-30`) rewrites `mkCtx q cq F m` to `mkCtxT q cq F m <ptab_lit> <upTab_lit>` and proves equality to `ctxLit` via `decide +kernel` using the standard derived `DecidableEq Ctx` (`Cert.lean:21`), which checks all 9 fields of `Ctx`.
- `hord` proves `orderQ ctxLit = <ord>` by `decide +kernel`.
- Finally, `not_hyp_of_rec6` (`R6.lean:236-244`) and `check43_of_rec` (`Cert.lean:156-160`) substitute `hctx` and `hord`, completely eliminating `ctxLit` and `ord` from the final theorem types.

### 4.3 Independent Check of `K25`'s `.r6` Leaf & Axiom/Token Audit

- In `K25/Part0.lean:13`, the unique `.r6` leaf corresponds to the all-zero labelling `lam(a) = 0` for all `a ∈ {0..6}` on $Q = K_{2,5}$ (`degQ = [5,5,2,2,2,2,2]`). Independently recomputed in Python: `wcheck = True`, and for every `u ∈ {0..3}` the two minimal covers are `S = 3` (`{0,1}`, `cap6 = min(9−0−5, 9−0−5) = 4`) and `S = 124` (`{2,3,4,5,6}`, `witK = [(124, [2,0,3], [4,1,5])]` satisfies `selfOK`, `cap6 = 1`), giving `Σ cap6 = 5 < 6 = nW_0` (and `< 8` for `u = 1,2,3`). Matches `GATE0C.md:53-54` exactly.
- Full-tree scan of `K4D9P/**/*.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` returned **0 code hits** (only 1 docstring word `axiom` in `AxX.lean:5`).
- Read-only check of build logs (`build_G.log`, `build_R6.log`, `build_X1_r2.log`, `build_X2_r2.log`, `build_X3_r2.log`, `rebuild0C.log`) confirms `non_zero = 0` across all modules and `AxR6` reports `[propext, Classical.choice, Quot.sound]` for all 6 audited theorems including `K4D9P.K25.not_hyp`, `K4D9P.not_hyp_of_rec6`, `K4D9P.r6_true`, `K4D9P.check43_sound`, and `K4D9P.not_hyp_of_closed`.

- **[INFO] `X1/Comb1.lean:608`, `X2/Comb1.lean:202`, `X3/Comb2.lean:1120`**: These prove `check43 q cq F m = false` (`closed`) rather than emitting a `Final.lean` instantiating `K4D9P.not_hyp_of_closed` (`Sound.lean:198`), consistent with `GATE0C.md:43-46`. Because `not_hyp_of_closed` takes `check43 q cq F m = false` directly with no extra hypotheses, `¬ Hyp` follows in one line.
- **[INFO] `GATE0C.md:46`**: Lists `33 + Final` modules for `K25`, whereas `K25/` contains 32 modules (`PtR0..6` + `Up` + `Ctx` + `Part0..21` + `Comb0`) plus `Final` (= 33 total). Purely a documentation count typo.

---

## (5) Generator & Mirror Audit (`gen/{ctx.py, emitX.py, emit6.py}`)

Every helper in `ctx.py`, `emitX.py`, and `emit6.py` was compared against `Check.lean`, `CertX.lean`, and `R6B.lean`:
- `ctx.py` mirrors `Check.lean` faithfully (`capU`, `upTab`, `r1forb`, `r2bad`, `h7`, `conf`, `bmask`, `adm`, `wcheck`, `orderQ`, `nsub` left-associative subtraction).
- `emitX.py` / `emit6.py` mirror `r2Eok`, `covD`, `DF`, `gate`, `wD`, `selfOK`, `cap6`, `r6all`, and emit `(a, b)` in the exact edge orientation of `c.cq` required by `c.cq.contains (a, b)`.

Findings:
- **[MINOR] `gen/emitX.py:97,132` and `gen/emit6.py:117,158` — Trailing `('skip', 'cap')` above the cut is misclassified as `('skip', 'cond')`**:
  In `treeX`, line 97 (`emitX.py:97`; `emit6.py:117`) pops all trailing skips regardless of reason:
  `while ch and ch[-1][0]=='skip': ch.pop()`
  Then, for any node emitted **above** the cut in `walk`, line 132 (`emitX.py:132`; `emit6.py:158`) reconstructs omitted trailing entries as `('skip', 'cond')`:
  `ch=tt[1][la] if la<len(tt[1]) else ('skip','cond')`
  which emits `Or.inl (by decide +kernel)` (attempting to prove `cond = false`) instead of `Or.inr (Or.inl (by decide +kernel))` (proving `capAny = true`).
  - **Impact**: Cannot compromise soundness — Lean's kernel checks `cond = false` and would reject the file at compile time. Did **not** trigger on `K25`, `X1`, `X2`, or `X3` (all 4 have `0` cap-skips in `Comb*.lean`), so all current certificates are unaffected. However, it is a latent generator bug that will cause build failure on any future vector where a trailing label (e.g. `la = 15`) above the cut passes `cond` and fails `capAny`. Fix: keep all 16 entries in `treeX` and strip trailing skips only inside `leanX`/`lean6` (or check `c.cond` in `walk` when `la >= len(tt[1])`).
- **[INFO] `gen/ctx.py:1`, `gen/emitX.py:19`, `gen/emit6.py:21,181` — Stale header comments**:
  `ctx.py:1` still says `K4D10C.Check43b`, and `emitX.py`/`emit6.py` stamp `emit.py` or `emitX.py` in generated `.lean` docstrings. Cosmetic only.

---

## Summary of Findings

| Severity | Location | Summary |
|---|---|---|
| **BLOCKING** | — | None |
| **MAJOR** | — | None |
| **MINOR** | `lean_probe/src/K4D9P/World.lean:40-42` | Static parameter well-formedness (`cqlt`, `Fdeg`, and looplessness via `cQ ↔`) lives inside `Hyp`; malformed concrete `(q, cq, F)` would make `¬ Hyp` vacuous. Verified non-vacuous on all 4 audited vectors (`K25`, `X1`, `X2`, `X3`). |
| **MINOR** | `lean_probe/gen/emitX.py:97,132`, `lean_probe/gen/emit6.py:117,158` | Popping trailing `('skip', 'cap')` entries in `treeX` makes `walk` emit `Or.inl` (`cond = false`) instead of `Or.inr (Or.inl ...)` (`capAny = true`) for trailing cap-skips above the cut. Soundness-safe (Lean rejects at build time); not triggered in `K25`/`X1`/`X2`/`X3`. |
| **INFO** | `lean_probe/src/K4D9P/World.lean:40` | Only the `←` direction of `cQ` is used in `K4D9P`; `↔` matches paper `C[Q] = cq`. |
| **INFO** | `lean_probe/src/K4D9P/{Check,Cert,World,Count,Sound}.lean` | Complete, exact Δ = 10 → 9 port from `K4D10G`; zero stray `10`s. |
| **INFO** | `lean_probe/src/K4D9P/R6B.lean:56` | `r6all` uses `c.adm` (`List.range (2^q)`), sound and fast at `q = 7`, would need E6-style DFS if ever used at `q ≥ 9`. |
| **INFO** | `lean_probe/src/K4D9P/X{1,2,3}/Comb*.lean` | Prove `closed : check43 … = false` without a `Final.lean` calling `not_hyp_of_closed` (consistent with `GATE0C.md`). |
| **INFO** | `k4d9/GATE0C.md:46` | Module count says `33 + Final` vs 32 + Final = 33 total for `K25`. |
| **INFO** | `lean_probe/gen/{ctx,emitX,emit6}.py` | Stale generator/module names in header comments. |

Lean review: PASS (0 BLOCKING, 0 MAJOR, 2 MINOR, 6 INFO; Hyp, Δ=9 port, CertX, R6B/R6, and K25/X1/X2/X3 certificates are mathematically sound and non-vacuous)
