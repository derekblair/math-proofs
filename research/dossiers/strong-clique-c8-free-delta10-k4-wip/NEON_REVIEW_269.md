# Adversarial Peer Review (Neon) — Draft PR #269: STRC6/k4d10 ($C_8$-free strong clique, $k = 4$, $\Delta = 10$, bound $49$)

**Reviewer:** Independent fresh session (Gemini 4 Neon, high effort)  
**Date:** 2026-12-02  
**Scope:** Static source audit of `k4d10/` (docs, Lean sources `K4D10Z`, `K4D10Y`, `K4D10F`, `K4D10G`, `K4D10M`, `K4D10S`, `K4D10V/W/X`, `lean/kglow_src`, and `kgen/src` statements; `big9/` generators; rebuild scripts and VERDICT7 errata E1–E10), plus independent read-only Python checks in `/tmp/nrev269`. No Lean/Lake/SAT/git/install commands executed.

---

## Executive Summary

- **Statement Fidelity (Axis 1): PASS.** `K4D10Z.c8free_strongClique_le_d10`, `K4D10Z.c8free_strongClique_le_maxDegree_d10`, and `K4D10Z.c8free_strongClique_le_fin_d10` state the exact headline theorem in pure Mathlib terms with zero vacuous or extra hypotheses.
- **Mathematics (Axis 2): PASS.** The Tutte–Berge barrier/cell framework, exhaustive $(|U|, T)$ cell closure at $\Delta = 10$, the `(4,3)` cell formalization, and the `Big34_9` (`K4D10Z`) 2-level individualisation WLOG, QH counting, and survivor hub argument are all mathematically sound (with only minor prose slips in `PROOF_K4D10.md` that are superseded by the Lean proofs).
- **Certificate Soundness & Axiom Hygiene (Axis 3): PASS.** Every certificate checker (`K4D10Z.chk_sound`, `K4D10S.CS.chk_sound`, `K4D10S.PC.pchk_sound`, `K4D10Y.HC.hchk_sound`, `K4D10G.chk_sound` + `check43_sound`, `K4D10G.qt_sound`, `K4D10G.qh_bound`) covers all leaf kinds cleanly. Zero forbidden tokens (`sorry`, `admit`, `native_decide`, `ofReduceBool`, `bv_decide`, `axiom`, `extern`, `unsafe`, `implemented_by`, `opaque`, `partial`, `trustCompiler`, `sorryAx`) appear across all 7,917 `.lean` files scanned; zero `decide` calls quantify over graphs.
- **Reproducibility & Documentation Hygiene (Axis 4): NEEDS FIXES (5 MAJOR, 4 MINOR).** While the transitive import closure of `K4D10Z.Thm` (7,340 `K4D10*` + 11 `KGLow` + 19 `KGen` modules) is covered by `rebuild_all.sh` + `kglow_rebuild.sh` with 0 topological errors and `big9`/`exterior` regeneration is byte-identical, five major reproducibility/documentation defects remain before PR #269 should be merged (most notably: the post-`K4D10F.C43` clean scratch rebuild has not yet completed; `sync_pr.sh` omits `qlist/` and `gen43cert/gen_jobs.py` crashes when `gen43cert/jobs/` is absent; `rebuild_all.sh:15` ignores `ChordSound` failure/cap violations; `big9/{gen9lean,gensurv}.py --install` still hardcode `/workspace/...` and `big9/b9all.sh` + `big9/README.md` are broken from empty oleans; and `README.md:53-55` contradicts itself by disclaiming the unconditional theorem two lines after claiming it).

**Findings Summary:** **0 BLOCKING**, **5 MAJOR**, **4 MINOR**.  
**Verdict:** **`ACCEPT-AFTER-FIXES`**

---

## Audit by Axis

### (1) Statement Fidelity — PASS

Checked `k4d10/lean/src/K4D10Z/Thm.lean:21-58`, `K4D10Z/Big9.lean:18-21`, `K4D10Y/Thm.lean:16-63`, `K4D10Y/Main.lean:28-32`, `K4D10Y/Stmt.lean:18-30`, `kgen/src/KGen/Defs.lean:25-44`, and `kgen/src/KGen/CCKP43M/Defs_A.lean:30-117`:

1. **`K4D10Z.c8free_strongClique_le_d10`** (`K4D10Z/Thm.lean:21-32`):
   - Type parameters: `{V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]`. Completely general finite vertex type in any universe; no hidden cardinality or nonemptiness assumptions.
   - Degree hypothesis: `(hmax : G.maxDegree ≤ 10)`.
   - $C_8$-freeness: `(hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)` — pure Mathlib `SimpleGraph.Walk.IsCycle`.
   - Strong clique: `(C : Finset (Sym2 V))`, `(hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)`, `(hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)` — pure Mathlib `SimpleGraph.lineGraph` + `SimpleGraph.edist`. Exact equivalence to `StrongAdj` (every pair of edges in `C` shares a vertex or is joined by an edge of `G`) is proved in `kgen/src/KGen/CCKP43M/Defs_A.lean:83-117` (`strongAdj_iff_lineGraph_edist_le_two`).
   - Conclusion: `C.card ≤ 7 * (10 - 3)` (definitionally `49`).
   - Proof delegates to `K4D10Y.c8free_strongClique_le_d10_of_big9` and discharges `Big34_9` unconditionally via `K4D10Z.big34_9_holds` (`K4D10Z/Big9.lean:18-21`).
2. **`K4D10Z.c8free_strongClique_le_maxDegree_d10`** (`K4D10Z/Thm.lean:35-45`): replaces `hmax` by `(hΔ : G.maxDegree = 10)` and states `C.card ≤ 7 * (G.maxDegree - 3)`. Sound (for $\Delta < 10$, $7(\Delta - 3) < 49$ is outside the $\Delta = 10$ claim; $\Delta \ge 11$ is PR #265).
3. **`K4D10Z.c8free_strongClique_le_fin_d10`** (`K4D10Z/Thm.lean:48-58`): exact `Fin N` specialization with `hmax : G.maxDegree ≤ 10` and `C.card ≤ 7 * (10 - 3)`.
4. **No custom definitions in final statements:** all three theorem signatures use exclusively Mathlib definitions.

---

### (2) Mathematics — PASS

1. **Tutte–Berge barrier and cell framework (`K4D10F/Frame.lean`, `K4D10F/Ext.lean`, `K4D10F/MainC.lean`, `K4D10M/Ladder.lean`):**
   - `KGen.tutte_berge_exists_strongClique` yields a barrier $U$ with $|U| + T \le 2k - 1 = 7$ (`K4D10F/MainC.lean:36`).
   - `K4D10F.frame` (`K4D10F/Ext.lean:77-92`) splits on 7-sparsity: if any 7-set spans $\ge 18$ edges of $C$, `k7c_dense` (`K4D10F/Frame.lean:24-85`) applies Lemma K7C (`K4D10M.K7.k7c`) to yield $|C| \le 49$; otherwise each exterior component satisfies $e \le hD(\lfloor n/2 \rfloor)$ via `Lad.lad` (`n ≤ 13`) and `Lad.cor1415_edges` (`n ∈ {14, 15}`), and superadditivity of `hD = [0, 3, 10, 17, 23, 30, 36, 49]` (`K4D10F/Frame.lean:88-94`) gives $|C| + e(G[U]) \le 10|U| + hD(T)$.
   - Independently verified in `/tmp/nrev269/verify_math.py`: `Lad.P n ≤ 2 * hD (n / 2)` for all $n < 14$, `hD` superadditivity for $a + b \le 7$, all `Ladder.lean` split inequalities and `cor1415` min-degree deletions, uniqueness of the $(6, 6)$ cut-vertex split reaching $P(11) = 60$ ($K_6 \cdot K_6$), and that the exact set of $(u, t)$ pairs with $u + t \le 7$ and $10u + hD(t) > 49$ is the 10 cells `(2,5), (3,4), (4,2), (4,3), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0)`. Every one of these 10 cells is dispatched in `K4D10F/MainC.lean:47-61` and `K4D10Y/Main.lean:28-32` through thin interfaces `K4D10Y/I/*.lean`.
2. **(4,3) cell (`K4D10G/Cell43/{Main,MainCore,Comp,Pat,Setup,Count,K7}.lean`):**
   - `MainCore.cell43_core` (`K4D10G/Cell43/MainCore.lean:24-146`) splits exhaustively on $E = e(H - U)$: $E \le 12$ (`closeLow`), $E \ge 18$ (`k7c_cell`), or $13 \le E \le 17$ where `comp_shape` leaves $|W| = 6$ (`C6`), $|W| = 7$ (`C7`), or $K_5 + K_3$ with $E = 13$ (`C8`). All 64 adjacency patterns of $G[U]$ are mapped via `S4` to the 11 atlas reps `REPS` (`Pat.lean:32-52`, `Setup.lean:74-83`). `K4D10G/Cell43/Main.lean:20-32` discharges all three closers unconditionally.
3. **`Big34_9` (`K4D10Z/{Norm,Bridge,Surv,Roots,Root,Big9}.lean`):**
   - **Normalisation WLOG (`K4D10Z/Norm.lean:126-228`):** `exists_norm` is an unconditional existence theorem for any graph $H$ on a 9-set $Q$ containing at least one edge (`hE`, obtained in `Bridge.lean:299-304` from $20 \le \text{avoid} \le |\text{inK } C\, Q|$). $v_0$ maximizes $Q$-degree over $Q$ (`Finset.exists_max_image`), $v_1$ maximizes $Q$-degree over $N_Q(v_0)$ (nonempty by `hE`), and `sort_label` sorts $Q$ via `List.mergeSort` by `(5 - cellF) * 16 + deg_Q` (valid since $\deg_Q \le 9 < 16$). Ties and degenerate/empty cells ($k_1 = 0$, $k_2 = 0$, etc.) are handled cleanly without extra assumptions; $1 \le d_0 \le 8$, $k_1 + 1 \le d_0$, $k_2 + d_0 \le 8$ yields $\sum_{d_0=1}^8 d_0(9 - d_0) = 120$ roots, all 120 dispatched in `K4D10Z/Roots.lean:132-298`.
   - **QH branch (`K4D10Z/Bridge.lean:359-377`):** `adm_nb` (`233-260`) builds `AdmS (gl H e) (nb e G x) (nb e G w)` for any $C$-edge $xw$ with $x \in U, w \notin U \cup Q$ via strong-cliqueness (`hsc.2`) and `cyc7`/`cyc6` $C_8$ exclusions. Absence of admissible pairs forces $\text{extNbrs } C\, U\, x \subseteq N_Q(x)$, giving $n_x \le \text{popc}(\text{nb } x) \le a$. With `acct3W`, `inK3` ($\le 3$), and `two_inK_le` ($2e(C[Q]) \le \text{degsum} \le 92 - 6a$), $|C| \le 3 + 3a + e(C[Q]) \le 49$.
   - **Survivor branch (`K4D10Z/Bridge.lean:378-442`):** Assuming $|C| \ge 50$: $\text{degsum} \le 42 \implies \text{avoid} \le e(C[Q]) \le 21$, and $20 + e(G[U]) \le \text{avoid} \implies \text{inK}(U) \le e(G[U]) \le 1$, so $\sum_{U} n_x \ge 28$ and (since $n_y \le 10$) every $x \in U$ has $n_x \ge 8$. If hub 0 (which has $Q$-degree 8) sees all 3 vertices of $U$, $\deg_G(e_0) \ge 3 + 8 = 11 > 10$. Otherwise some $x \in U$ misses hub 0; fact F1 gives $|N_Q(x)| \le 3$, so $x$ has $\ge 5$ exterior $C$-neighbours $w \notin U \cup Q$, each yielding an admissible pair that by F2 must cover hub 0, forcing $w \sim e_0$ and $\deg_G(e_0) \ge 8 + 5 = 13 > 10$ (`caseA` uses $\ge 7 + 5 = 12$).
   - **Independent Python checks (`/tmp/nrev269/verify_math.py`, `/tmp/nrev269/verify_trees.py`):**
     - Decoded all 3 `survs` from `K4D10Z/Root.lean:26`: all 3 are symmetric, loopless, $C_8$-free, zero bits outside $[0,8]^2$, degree sequences `[8,7,3,3,3,3,3,3,7]` (20 edges, hubs `{0,1,8}`), `[8,8,8,3,3,3,3,3,3]` (21 edges, hubs `{0,1,2}`), `[8,8,7,3,3,3,3,3,2]` (20 edges, hubs `{0,1,2}`), each having 6 independent leaves, 56 $P_7$-free sets, 39 admissible pairs, and satisfying F1 and F2 independently.
     - Independently replayed all 120 roots of `big9/trees.txt` without importing `gen9.py`: 120/120 roots passed (`F`: 42,724; `S`: 17,189; `Lsum`: 6,589; `Ldeg`: 6,751; `Lqh`: 3,966; `Lsurv`: 3; total 17,309 leaves, 34,498 nodes).
4. **Informal prose in `PROOF_K4D10.md`:** All mathematical arguments checked (§A K7C, §B K4P, §C small cells, §D $(2,5)$ $K_6 \cdot K_6$, §J QH + Hub′, §M classes 1–5, §N–§P ext43/STAR/gen43, §S CH/LADDER, §V Lemma Q). Two tiny prose slips in §A and §J are noted under Minor Finding M4 below; both are superseded by the clean Lean proofs.

---

### (3) Certificate Soundness & Axiom Hygiene — PASS

1. **`K4D10Z.chk_sound` (`K4D10Z/Chk.lean:185-271`) and `K4D10Z/Sound.lean:1-330`:**
   - Inductive tree `T` (`Chk.lean:54-63`) has 9 constructors: `forb`, `inc`, `exc`, `split`, `sum`, `deg`, `qh`, `surv`, `ext`.
   - `chk_sound` proves `Res g survs` by structural induction covering **all 9 constructors**:
     - `forb`: `witOK 9 A c` + `C8free 9 g` forces `g c[0] c[1] = false` (`forb_ne`, `Chk.lean:167-183`), maintaining `Inv g A (add F ...)`.
     - `inc` / `exc`: restricted to `Pp` / `Pm` pairs (`hH.hPp` / `hH.hPm`), preserving `Inv`.
     - `split`: exhaustive case split on `g a b : Bool`.
     - `sum`: `degsum g ≤ sumD ge F < 40` contradicts `hH.hsum` (`40 ≤ degsum g`).
     - `deg i j`: `(i, j) ∈ ge` gives `cntA A j ≤ degg g j ≤ degg g i ≤ Dn F i`, contradicting `Dn F i < cntA A j`.
     - `qh`: checks `R7 == masks w7`, `R6 == masks w6`, all paths in `A` (`pathOK`), `noself`, `abound R7 a`, `6*a + sumD ge F ≤ 92`, and `nd A R7 R6 (fun _ _ => false) 9 0 0 0 0 = true`; `masks_sound`, `abound_sound`, `adm_fin` (`Sound.lean:78-93, 142-146, 286-327`) derive `QHres g`.
     - `surv k`: checks `k < survs.length`, `A == survs.getD k 0`, and `full A F` (every distinct pair `< 9` is in `A` or `F`, diagonal not in `A`), proving `∀ x < 9, ∀ y < 9, g x y = has (survs.getD k 0) x y`. (`Surv.lean:32-38` additionally kernel-checks `has s x y = false` for `9 ≤ x ∨ 9 ≤ y` with `x, y < 16` so `Inv g s 0` holds.)
     - `ext`: discharged by `hext : ExtOK (fun A F => Inv g A F → Res g survs) exts` (`extOK_mem`, `Chk.lean:45-52`).
2. **Other checkers audited:**
   - `K4D10S.CS.chk_sound` (`K4D10S/ChordSound.lean:84-172`): covers `forb`, `deg`, `split`.
   - `K4D10S.PC.pchk_sound` (`K4D10S/PathCert.lean:89-126`): covers `wit`, `cnt`, `split`.
   - `K4D10Y.HC.hchk_sound` (`K4D10Y/HamCert.lean:53-105`): covers `wit`, `cnt`, `deg`, `split`.
   - `K4D10G.chk_sound` (`K4D10G/Cert.lean:97-135`): covers `skip`, `cap`, `r2`, `full`, `node`, paired with graph-level `K4D10G.check43_sound` (`K4D10G/Sound.lean:189-201`).
   - `K4D10G.qt_sound` (`K4D10G/QTree.lean:134-231`): covers `node`, `cnt`, `deg`, `core`, `surv`.
   - `K4D10G.qh_bound` (`K4D10G/QH.lean:125-145`): explicit path-witness soundness.
3. **Forbidden token & `decide` audit across all 7,917 `.lean` files (`k4d10/lean/src`, `k4d10/lean/kglow_src`, `kgen/src`):**
   - **0** code hits for `sorry`, `admit`, `native_decide`, `ofReduceBool`, `bv_decide`, `axiom`, `extern`, `unsafe`, `implemented_by`, `opaque`, `partial`, `trustCompiler`, `sorryAx`.
   - **0** `decide` / `decide +kernel` calls over graphs: all 35,532 `decide +kernel` sites (including 6,011 chunk theorems in `K4D10Z/P/*.lean` and 21 concrete checks in `K4D10Z/Surv.lean`) operate on closed concrete `Nat`/`Bool`/`List` data (`K4D10G/Cell43/Pat.lean:25-61` quantifies over 6 concrete `Bool`s = 64 patterns, not `SimpleGraph`). The 15 lines where `decide` appears alongside graph symbols are all `Bool`-valued coercion helpers (`decide (G.Adj ...)`) inside definitions/lemmas or `Nat` arithmetic (`Staircase_Expand.lean:249`).
4. **`K4D10Z/P` module structure:** verified in `/tmp/nrev269/verify_deep.py`: 395 modules, 30 skeletons (max 15 child modules, $\le 90$), 365 leaf-part modules (max 100 leaves in `R621_5.lean`), 6,011 `decide +kernel` chunks, all 396 `build_list.txt` modules logged with final `rc=0` and `VmHWM ≤ 619 MiB` in `big9/builds_1202.tsv`.

---

### (4) Reproducibility & VERDICT7 Errata E1–E10 Audit — NEEDS FIXES

#### Independent Verification Results (`/tmp/nrev269/verify_repro.py`, `/tmp/nrev269/verify_deep.py`)
- **Full transitive closure of `K4D10Z.Thm`:** 7,340 `K4D10*` modules + 11 `KGLow` modules + 19 `KGen` modules.
- **Build coverage & topological order:** Every single one of the 7,340 `K4D10*` modules and 11 `KGLow` modules is built by `lean/kglow_rebuild.sh` + `lean/rebuild_all.sh` + `lean/rebuild_asm.sh` with **0 missing modules**, **0 topological ordering errors**, and **0 `KGN`/`KGL` flag errors** across `bridge_modules.txt` and `assembly_modules.txt` (1,475 modules, with `K4D10F.C43` at line 5 before `K4D10F.MainC` at line 6, and `K4D10X.T91p`/`T91`, `T98p`/`T98` at lines 930–931, 938–939).
- **Hash & regeneration checks:**
  - `lean/kglow_src`: `SHA256SUMS` (9 files) + `SHA256SUMS.extra` (2 files) PASS.
  - `lean/src/K4D10G/V`: matches `gen43cert/V_SHA256.txt` (3,944 `.lean` files) PASS.
  - `big9/gen9lean.py --out /tmp/nrev269/genlean 400 4` + `big9/gensurv.py --out /tmp/nrev269/genlean`: all 398 Lean files (`Root.lean`, `Roots.lean`, `Surv.lean`, 395 `P/*.lean`) + 3 `.txt` files (`modules.txt`, `build_list.txt`, `surv.txt`) are **byte-identical** to shipped copies.
  - `exterior/certsplit.py`: all 116 `K4D10S/CH/*.lean` files regenerate **byte-identical** from `exterior/certs/` or `exterior/`.

#### VERDICT7 Errata E1–E10 Status
| Erratum | Claimed Fix (`LEAN_PLAN` rev 22) | Verified Status |
|---|---|---|
| E1 (`big9/b9c.sh` missing from PR) | `sync_pr.sh:5` copies `big9/*.sh` | **Fixed** (but `sync_pr.sh:5` still omits `qlist/` and `big9/*.tsv`; see MAJOR-2) |
| E2 (`exterior/buildch.sh` cert path) | `certsplit.py:9` checks `certs/` then `.`; `buildch.sh` stops on fail | **Fixed** (116/116 byte-identical) |
| E3 (`K4D10G/V` regen; `__pycache__`) | `rebuild_all.sh:10-12` regens & checks `V_SHA256.txt`; `sync_pr.sh:5` prunes `__pycache__` | **Fixed** (note minor count 3,944 vs 3,945; see MINOR-4) |
| E4 (`Roots.lean`/`build_list`/`surv.txt`) | Generated by `big9/gen9lean.py:202-237` | **Fixed** (byte-identical) |
| E5 (`gen9lean.py`/`gensurv.py` paths) | Default `--out big9/genlean`; `--install` for live tree | **Incomplete** — `--install` still hardcodes `/workspace/research/STRC6/k4d10/lean/src` and `big9/README.md:38` is stale (see MAJOR-4) |
| E6 (`kglow_rebuild.sh` 2 extra mods) | `kglow_rebuild.sh:8,15-18` builds both with `cK.sh KGN=1` | **Fixed** (matches 11-module `KGLow` closure) |
| E7 (`Sound`/`Chk` async abort) | `c.sh:28` / `cK.sh:28` pass `-DElab.async=false` + 3 retries | **Fixed** |
| E8 (`b9c.sh` exit 1 on success) | `b9c.sh:8,25,27` tracks `fail=0` and `exit $fail` | **Fixed** in `b9c.sh`, **NOT fixed** in `b9all.sh` (see MAJOR-4) |
| E9 (`Root.olean.private` stale) | Rebuilt in `v7fix/fix1.sh:7` (`fix1.log:5`, 262 MiB) | **Fixed** |
| E10 (`T91`/`T98` > 1000 MiB; cap check) | `T91p`/`T98p` split (≤ 894 MiB); `c.sh:38`/`cK.sh:38` enforce `CAP=1000`; `K4D10F.C43` added after `MainC` hit 1001 MiB | **Incomplete** — post-`K4D10F.C43` clean scratch rebuild not yet completed (see MAJOR-1) and `rebuild_all.sh:15` ignores `ChordSound` cap/failure (see MAJOR-3) |

---

## Findings

### BLOCKING Findings

None. (Zero mathematical, statement-fidelity, soundness, or axiom defects.)

---

### MAJOR Findings

#### MAJOR-1: Clean scratch rebuild after the VERDICT7 E1–E10 fixes and the `K4D10F.C43` split has not completed
- **Evidence:**
  - `k4d10/v7fix/finish_report.txt:1-5` and `k4d10/lean/notes/overcap.log:27`: scratch run 2 exited with status 1 at `K4D10F.MainC` (`rc=99`, `VmHWM 1001 MiB > 1000`) after 27,535 identical artifacts (before reaching the assembly and `K4D10Z` tail).
  - `k4d10/LEAN_PLAN_K4D10.md:419-422`: `K4D10F/C43.lean` was introduced and `K4D10F/MainC.lean` edited afterward (22:58 PST), and only 8 modules (`K4D10F.C43`, `K4D10F.MainC`, `K4D10Y.I.Frame`, `K4D10F.Small`, `K4D10Y.I.C42`, `K4D10Y.Main`, `K4D10Y.Thm`, `K4D10Z.Thm`) were rebuilt in the shipped tree via `k4d10/v7fix/fix2.sh:4` (`v7fix/fix2.log:1-17`).
  - `k4d10/v7fix/fix2.sh:5` grepped only `VmHWM|rc=|error` (omitting `axioms`), so `v7fix/fix2.log` does not record `#print axioms` after the `C43`/`MainC` edit, and `k4d10/v7fix/scratch_launch3.log` (23:01 PST) is 0 bytes with no recorded completion of scratch run 3.
  - Consequently, the post-fix `rebuild_all.sh` / `rebuild_scratch.sh` pipeline with `CAP=1000` enforced has not yet been demonstrated end-to-end through `K4D10V/W/X/Y/Z` (several downstream modules previously ran near cap, e.g., `K4D10V.Graph` at 976–982 MiB in `VERDICT6`/`VERDICT7`).
- **Exact Fix:**
  1. Run `lean/rebuild_scratch.sh` (scratch run 3) to `ALL_DONE` / `exit 0` from empty olean dirs against the final committed PR revision containing `K4D10F.C43`, `K4D10X.T91p`/`T98p`, and all fixes below.
  2. Verify all rebuilt artifacts against `/tmp/K4D10`, verify peak VmHWM ≤ 1000 MiB on every module, and record the final `#print axioms` output for `K4D10Z.{big34_9_holds, c8free_strongClique_le_d10, c8free_strongClique_le_maxDegree_d10, c8free_strongClique_le_fin_d10}` in `LEAN_PLAN_K4D10.md` and `README.md`.

#### MAJOR-2: Documented `(4,3)` bridge regeneration fails in the PR — `sync_pr.sh` omits `qlist/` and `gen43cert/gen_jobs.py` crashes when `gen43cert/jobs/` is absent
- **Evidence:**
  - `k4d10/README.md:132-141` gives a 5-step recipe to regenerate the `(4,3)` bridge sources: steps 1, 3, and 4 run inside `qlist/tree/` (`q43tree.c`, `emit_qtree.py`, `gen_cell7.py`, `gen_cell6.py`, `gen_disp.py`, `gen_cell43.py`), and step 2 runs `cd gen43cert && python3 gen_jobs.py --emit`, explicitly noting `gen43cert/jobs/JOBS.json` is *"not shipped in the PR"*.
  - `k4d10/sync_pr.sh:5` never copies `qlist/` at all (only `checks`, `search`, `pathcert`, `gen43cert`, `lean`, `w70d10`, `w60d10`, `w52d10`, `hamcert`, `big9`, `exterior`). Thus steps 1, 3, and 4 cannot be executed from the PR tree.
  - `k4d10/gen43cert/gen_jobs.py:110,154-155` calls `os.makedirs(OUT, exist_ok=True)` for `../lean/src/K4D10G/Jobs`, but **never** creates `jobs/` before `open('jobs/JOBS.json', 'w')` (line 154) and `open('jobs/MODULES.txt', 'w')` (line 155). In a clean PR checkout where `gen43cert/jobs/` is not shipped, step 2 (`python3 gen_jobs.py --emit`) immediately fails with `FileNotFoundError`.
  - Additionally, `k4d10/sync_pr.sh:5` copies `big9/*.{py,txt,c,md,sh}` but omits `big9/builds_1202.tsv`, which is referenced as evidence by `k4d10/lean/notes/k4d10z_hwm_1202.txt:10`.
- **Exact Fix:**
  1. In `k4d10/gen43cert/gen_jobs.py`, add `os.makedirs('jobs', exist_ok=True)` immediately before line 154.
  2. In `k4d10/sync_pr.sh:5`, add `mkdir -p $D/qlist/tree; cp $S/qlist/*.py $S/qlist/*.c $S/qlist/*.json $D/qlist/; cp $S/qlist/tree/*.py $S/qlist/tree/*.c $S/qlist/tree/*.txt $S/qlist/tree/*.json $D/qlist/tree/;` and include `cp $S/big9/builds_1202.tsv $D/big9/` (or remove the broken reference in `k4d10z_hwm_1202.txt:10`).

#### MAJOR-3: `lean/rebuild_all.sh:15` ignores build failures and cap violations on `K4D10S.ChordSound` (because `c.sh`/`cK.sh` always exit 0)
- **Evidence:**
  - `k4d10/lean/c.sh:42` and `k4d10/lean/cK.sh:42` end with `echo "rc=$rc $m"` (exit status 0 even when `$rc` is `1` or `99`).
  - `k4d10/lean/rebuild_all.sh:15`:
    `NEED=1000 SETUP=1 ./c.sh K4D10S.ChordSound | rg "VmHWM|rc="`
    Unlike every other invocation in `rebuild_all.sh` (lines 18–19, 22–23, 27–28, 33–34, 36, 41–43), line 15 does not check `rc=0`. If `K4D10S.ChordSound` fails or breaches `CAP=1000` (`rc=99`), line 15 still succeeds with exit code 0 and the script continues.
  - Related diagnostic bug: in `k4d10/lean/rebuild_all.sh:36` (`K4D10G.V.All`) and `k4d10/lean/rebuild_asm.sh:25` (`K4D10Z.Norm`), `echo "$o" | rg "VmHWM|rc="` runs under `set -e` without `|| true`; if `c.sh` fails early (e.g., `setup failed` with no `VmHWM`/`rc=` line), `rg` exits 1 and aborts before printing `echo "$o" | tail -20`.
- **Exact Fix:**
  1. Replace `k4d10/lean/rebuild_all.sh:15` with:
     ```bash
     o=$(NEED=1000 SETUP=1 ./c.sh K4D10S.ChordSound 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
     echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED K4D10S.ChordSound"; exit 1; }
     ```
  2. Guard the display `rg` calls on `k4d10/lean/rebuild_all.sh:36` and `k4d10/lean/rebuild_asm.sh:25` with `|| true` (or capture `r=$(echo "$o" | rg ... || true)` as in the surrounding loops), and ideally have `c.sh`/`cK.sh` document clearly (or return `$rc`) rather than returning 0 on `rc != 0`.

#### MAJOR-4: Incomplete VERDICT7 E5/E8 fixes in `big9/` — `--install` still hardcodes `/workspace/...`, and `big9/b9all.sh` + `big9/README.md` fail from empty oleans
- **Evidence:**
  - `k4d10/big9/gen9lean.py:16`: `if INSTALL: LEAN = '/workspace/research/STRC6/k4d10/lean/src'; TXT = HERE`
  - `k4d10/big9/gensurv.py:9`: `if _a[:1] == ['--install']: SURVF = '/workspace/research/STRC6/k4d10/lean/src/K4D10Z/Surv.lean'`
    Running `--install` from a clone or scratch checkout outside the mount namespace still overwrites `/workspace/research/STRC6/k4d10/lean/src` instead of the script's own tree (`os.path.dirname(HERE)/lean/src`).
  - `k4d10/big9/README.md:38` instructs `... && python3 gen9lean.py 400 4 && python3 gensurv.py`, which after E5 writes to `big9/genlean/` rather than `lean/src/` and fails to mention `--out DIR` / `--install`.
  - `k4d10/big9/README.md:37` instructs `Build: big9/b9all.sh (parts, restartable), then lean/rebuild_asm.sh (K4D10Z section)`. However, `k4d10/big9/b9all.sh:1-9`:
    1. Does not build `K4D10Z.Sound`, `K4D10Z.Chk`, or `K4D10Z.Root` (which `build_list.txt` does not contain, yet every `K4D10Z.P.*` imports `K4D10Z.Root`), so running `b9all.sh` before `rebuild_asm.sh` on empty oleans fails immediately.
    2. Lacks `set -e` and `STOP=1` and ignores `./b9c.sh $m`'s exit status (line 7), printing `ALLDONE` with exit status 0 even when every module fails.
    3. Skips by `[ $o -nt $src ]` (line 6) rather than `RESUME=1` + `/tmp/K4D10/done/$m`.
- **Exact Fix:**
  1. In `k4d10/big9/gen9lean.py:16`: change to `if INSTALL: LEAN = os.path.join(os.path.dirname(HERE), 'lean', 'src'); TXT = HERE`.
  2. In `k4d10/big9/gensurv.py:9`: change to `if _a[:1] == ['--install']: SURVF = os.path.join(os.path.dirname(HERE), 'lean', 'src', 'K4D10Z', 'Surv.lean')`.
  3. In `k4d10/big9/b9all.sh`: add `set -e`, derive `B="$(cd "$(dirname "$0")" && pwd)"`, and run `STOP=1 RESUME=1 "$B/b9c.sh" K4D10Z.Root $(cat "$B/build_list.txt") K4D10Z.Surv` (after checking/building `K4D10Z.Sound` and `K4D10Z.Chk`).
  4. Update `k4d10/big9/README.md:37-38` to document `--out DIR` / `--install` and the exact prerequisite/build order (`lean/rebuild_asm.sh` or `Sound`/`Chk` before `b9all.sh`).

#### MAJOR-5: Directly self-contradictory and stale status claims in `k4d10/README.md` (and `k4d10/PROOF_K4D10.md`)
- **Evidence:**
  - `k4d10/README.md:53-55` claims: `**Unconditional (2026-12-02 09:55 PST): K4D10Z.Thm c8free_strongClique_le_d10, …**` and in the very same paragraph (lines 53–55) says: *"Rebuild: the assembly section of lean/rebuild_all.sh (assembly_modules.txt, 1,463 modules). Closing Big34_9 needs the §T classification (all 71 9-vertex Hub′ graphs have A(Q) ≤ 4, search/qfilter34.json) as a symmetry-reduced kernel-checked certificate. The unconditional theorem is not yet claimed."*
  - `k4d10/README.md:3-5` still states: *"Status (2026-12-01 ~22:00 PST)... Part of it is Lean (below); the rest is hand + computation, not yet Lean."*
  - `k4d10/README.md:67-68`: *"The graph-level soundness of check43 is not yet Lean."*
  - `k4d10/README.md:75-76`: *"Not yet Lean: the cell-level counting, and the computational closures (§M vectors, wud, QH, ext43/STAR/gen43, §T). See LEAN_PLAN_K4D10.md rev 14."*
  - `k4d10/README.md:83`: *"NOT yet unconditional"*; `k4d10/README.md:126`: *"(The full Δ = 10 theorem is NOT yet proved; see K4D10F below.)"* (no `K4D10F` section follows).
  - `k4d10/README.md:53` cites `assembly_modules.txt, 1,463 modules`; the file now has **1,475** modules and is run via `lean/rebuild_asm.sh`.
  - `k4d10/PROOF_K4D10.md:2, 95, 234, 505` retain stale notes (*"NOT Lean-ready"*, *"No Lean"*, *"The (4,3) cell is therefore solver-free but not Lean"*, *"do not cite this as unconditional yet"*).
- **Exact Fix:**
  1. In `k4d10/README.md`: replace lines 3–5 with a current unconditional status banner citing `K4D10Z.Thm`; delete the contradictory trailing two sentences on lines 53–55; update the `assembly_modules.txt` count to `1,475` (and reference `lean/rebuild_asm.sh`); remove or mark as historical the superseded "not yet Lean / NOT yet unconditional" clauses on lines 67–68, 75–76, 83, and 126.
  2. Add a 2-line status header at the top of `k4d10/PROOF_K4D10.md` clarifying that the paper/computational sections are historical exposition now superseded by the unconditional Lean proof `K4D10Z.Thm`.

---

### MINOR Findings

#### MINOR-1: `gen43cert/build_vec.sh:8-9` bypasses `RESUME=1` and `/tmp/K4D10/done` markers
- **Evidence:** `k4d10/gen43cert/build_vec.sh:8` unconditionally skips any module with `[ /tmp/K4D10/olean/$f.olean -nt src/$f.lean ]`, even when `RESUME` is unset or `/tmp/K4D10/done/$m` is missing (inconsistent with `c.sh:16`, `cK.sh:16`, and `b9c.sh:11`, and unsafe if a non-clean run was interrupted mid-write). Line 9 also keeps a redundant outer 3-try `PANIC` loop wrapping `c.sh`'s own 3-try loop (`c.sh:19-36`).
- **Exact Fix:** Remove lines 8–9's ad-hoc `-nt` check and outer retry loop in `k4d10/gen43cert/build_vec.sh`, invoking `o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1)` directly so `RESUME=1` and environmental retries are handled uniformly by `c.sh`.

#### MINOR-2: Hardcoded `/workspace/research/STRC6/k4d10` paths across build and generator scripts
- **Evidence:** Absolute `/workspace/research/STRC6/k4d10` paths are hardcoded in `lean/rebuild_all.sh:9`, `lean/rebuild_asm.sh:5`, `lean/kglow_rebuild.sh:7`, `lean/c.sh:11`, `lean/cK.sh:11`, `big9/b9c.sh:6`, `big9/b9all.sh:3`, `exterior/buildch.sh:5-6`, `gen43cert/build_vec.sh:4`, `gen43cert/bridge_order.py:6,25`, `w60d10/asm_order.py:5`, and `qlist/tree/{gen_disp,gen_cell6,gen_cell7,gen_cell43,emit_qtree}.py`. External box dependencies (`/tmp/KGEN/olean`, `lean/notes/mlp.txt`, `memacct.py`, `run_low_lean_candidate_v3.sh`) are likewise hardcoded, so reproduction outside this host requires patching or `rebuild_scratch.sh`'s `unshare -rm` bind-mount.
- **Exact Fix:** Compute script-relative roots (`L="$(cd "$(dirname "$0")" && pwd)"` in bash; `os.path.dirname(os.path.abspath(__file__))` in Python) and document the external KGen (19 modules from `kgen/src`) + Mathlib (`lean/notes/mlp.txt`) prerequisites explicitly in `README.md`.

#### MINOR-3: Incomplete `KGLow` sentinel check in `c.sh`/`cK.sh` and hardcoded cap in `b9c.sh`
- **Evidence:**
  - `k4d10/lean/c.sh:17` and `k4d10/lean/cK.sh:17` check only `[ ! -f $KGLO/KGLow/Woodall_Dirac.olean ]`, omitting `Staircase_Expand.olean` and `Step5Bipartite_Sharp.olean` added in E6.
  - `k4d10/big9/b9c.sh:23` hardcodes `1000` instead of `${CAP:-1000}` (unlike `c.sh:38` and `cK.sh:38`).
- **Exact Fix:** Check all three `KGLow` sentinel oleans in `c.sh:17` and `cK.sh:17`, and replace `1000` with `${CAP:-1000}` in `big9/b9c.sh:23`.

#### MINOR-4: Minor math-prose slips, redundant `SurvF` hub fields, and artifact-count nits
- **Evidence:**
  - `k4d10/PROOF_K4D10.md:11` (§A K7C step iv): `Σ_Z (Δ − 6 + d_M) ≥ Δ − 6 + |M| ≥ |M| + 1` implicitly assumes $M \ne \emptyset$ (so $|Z| \ge 1$); when $M = \emptyset$, $Z = \emptyset$ and step (iii) already gives $|C| \le 7(\Delta - 3)$. (Lean `K4D10M.K7.k7c` proves $|C| \le 7(\Delta - 3)$ directly for $\Delta \ge 6$.)
  - `k4d10/PROOF_K4D10.md:88` (§J Hub′): when $h_x = 1$, $x$'s $\ge 5$ $W$-neighbours each see 2 missing hubs ($\ge 10$ incidences); when $h_x = 2$, $h_x + h_y + h_z \ge 4$ immediately yields $\ge 9$ without needing the $n_x = 9$ sub-split (and $|N_Q(x)| \le h_x + 1 \le 3$ gives $\ge 6$ $W$-neighbours). Superseded by Lean `K4D10Z.Br.big34_9_of`.
  - `k4d10/lean/src/K4D10Z/Surv.lean:14-18` and `K4D10Z/Bridge.lean:19-20, 379, 420-441`: `SurvF` proves degree $\ge 7$ and F1/F2 for three hubs `{0, h1, h2}`, whereas `Bridge.lean:420-441` only uses hub `0` (`Or.inl hb0` and `(F2 S T h).1`). Harmlessly stronger lemma; clarify in `Bridge.lean:19-20` docstring that hub 0 alone suffices.
  - `k4d10/lean/rebuild_all.sh:4` and `k4d10/LEAN_PLAN_K4D10.md:403` state `3,945` files checked against `V_SHA256.txt`; `V_SHA256.txt` hashes **3,944** `.lean` files (the 3,945th file in `K4D10G/V/` is `V_LIST.txt`, not in `V_SHA256.txt`). Also `k4d10/big9/gen9lean.py:172` contains a dead no-op line (`nleaves += LC.get(id(t0), 0) if False else 0`), and `k4d10/big9/builds_1202.tsv` includes 6 earlier scratch/test rows (`K4D10Z.X.*`, one with `rc=1`) alongside the 396 passing certificate modules.
- **Exact Fix:** Add the $M \ne \emptyset$ caveat in `PROOF_K4D10.md:11`, note the single-hub simplification in `PROOF_K4D10.md:88` and `K4D10Z/Bridge.lean:19-20`, correct "3,945" → "3,944 `.lean` files (+ `V_LIST.txt`)" in `rebuild_all.sh:4` / `LEAN_PLAN_K4D10.md:403`, and remove the dead line in `big9/gen9lean.py:172`.

---

## Verdict

**`ACCEPT-AFTER-FIXES`**

The mathematics, pure-Mathlib theorem statements (`K4D10Z.c8free_strongClique_le_d10`, `_maxDegree_d10`, `_fin_d10`), certificate soundness proofs, and axiom hygiene (`0` forbidden tokens, `0` graph-level `decide`) are completely solid and pass adversarial review with **zero blocking defects**. Before merging PR #269, fix **MAJOR-1 through MAJOR-5** (especially completing the post-`K4D10F.C43` clean scratch rebuild to `exit 0` with final `#print axioms` logged, fixing `sync_pr.sh` + `gen43cert/gen_jobs.py` + `rebuild_all.sh:15` + `big9/{gen9lean.py,gensurv.py,b9all.sh,README.md}`, and resolving the self-contradictory status claims in `README.md`).
