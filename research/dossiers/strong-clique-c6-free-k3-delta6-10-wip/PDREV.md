# Adversarial Review: Route Decision and Pushdown Lemmas for $k = 3$, $\Delta = 6..10$

- **Reviewer:** Fresh independent session (adversarial review per [BRIEF_PDREV.md](file:///workspace/research/STRC6/BRIEF_PDREV.md))
- **Targets Audited:**
  - Coordinator route decision (`Tier 1 (Δ ≥ 10) → Lean`, then `Tiers 2–3`, then `Δ = 7` residual SAT pilot; defer `Δ = 6` pilots);
  - [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md) and [FEASIBILITY_CRITIQUE.md](file:///workspace/research/STRC6/d6/FEASIBILITY_CRITIQUE.md);
  - Baseline Lean-verified proof [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) and compiled Lean modules under [ld3/src/LD3/](file:///workspace/research/STRC6/ld3/src/LD3/) ([BUILD_REPORT.md](file:///workspace/research/STRC6/ld3/BUILD_REPORT.md)).
- **Scope & Rules:** Read-only outside `STRC6/d6/PDREV.md`(+.sha256) and `/tmp/pdrev/`; independent Python checks run under `ulimit -v 1200000` and `nice -n 19`, `< 2 min` each; zero Lean, `cake_lpr`, LRAT, git, network, or `W=29` touches. Writing incrementally item by item.

---

## (1) Review of the Route Decision and Execution Order

### 1.1 What Is Right About the Coordinator's Decision

Given the live box constraints (**one `agy` session at a time**, **Lean-only gate comfortable around `~250 MB/module`** — `LD3` peaked at `257 MB` in `LD3.CaseU5_Algebra` and replayed cleanly in `40 s` — **`cake_lpr` jobs allowed only when the memory gate is open**, **`W=29` paused**):

1. **Pushing `PROOF_1A` down before committing to $\Delta = 6$ SAT is strictly the right macro-order.**
   - Pure Lean pushdown needs **zero `cake_lpr`**, **zero LRAT disk**, and **zero external TCB**, so it makes deterministic progress regardless of whether the heavy-job memory gate is open or closed.
   - Its lemmas are **directly reused downstream** at $\Delta = 7$ and $\Delta = 6$: `P10-B` ($K_3$-killer) works down to $\Delta \ge 7$; `P8-B` (`ExtR3`) works down to $\Delta \ge 6$ and collapses the $|U| \le 3$ component catalogs at both $\Delta = 7$ and $\Delta = 6$; and $|U| = 5$ closure (`M2_p3weak` + 3-tuple bridge for $\Delta \ge 6$) is the exact prerequisite for Rank #2's `n' ≤ 24` cut in $\Delta = 6$ `ReducedWitness` (eliminating 56 largest leaves at `r₀ = 7, 8`) as well as Rank #3's hybrid Tutte–Berge route.
   - Banking $\Delta \ge 10$ (and then $\Delta \ge 8$) early locks in clean, zero-TCB milestones before facing the high-variance `r₀ = 8` RSS risk at $\Delta = 6$.

2. **Landing Tier 1 ($\Delta \ge 10$) in Lean first is a genuinely high-ROI quick win.**
   - Provided `P10-A` and `P10-B` pass Section (2)'s line-by-line audit, Tier 1 touches only two places (`CaseU5_Algebra.lean` and a new `CaseU4_K3.lean` module) and reuses ~95% of `LD3` verbatim.
   - Keeping `P10-B` in its own module (`LD3/CaseU4_K3.lean`) rather than appending to `LD3/CaseU4.lean` (already `576` LOC / `223 MB`) ensures every module stays comfortably near or below the `~250 MB` Lean-only gate (`LD3.CaseU5_Algebra` is already `257 MB`).
   - `P10-B` is **permanent** (used verbatim at $\Delta = 10, 9, 8, 7$), and `P10-A` is so tiny (~20 LOC) that any later replacement by `M2_p3weak` wastes negligible effort.

### 1.2 Three Flaws in the Proposed Order — and a Better Order

Despite the sound macro-direction, the coordinator's exact sequence (`Tier 1 → Lean`, then `Tiers 2–3`, then `Δ = 7 pilot`, defer `Δ = 6 pilots`) has **three operational flaws** under `one agy at a time` + `episodic memory gate`:

1. **Do NOT formalize Tier 2 ($\Delta = 9$) separately from Tier 3 ($\Delta = 8$).**
   - Every single Tier 2 lemma in `PUSHDOWN_DESIGN.md` is **100% subsumed and discarded** by Tier 3:
     - `P9-A` (Lemma R4, $h'(5)=33$) $\subset$ `P8-A` ($h'' = (0, 3, 10, 14, 22, 30)$);
     - `P9-B` (Lemma R3, 3 graphs) $\subset$ `P8-B` (`ExtR3`, 6 graphs + two 7-edge closures);
     - `P9-C` (`|U| = 4`, $\Delta = 9$) $\subset$ `P8-C` (`|U| = 4`, $\Delta = 8$);
     - `P9-D` (`|U| = 5`, $\Delta = 9$) $\subset$ `P8-D` (`M2_p3weak`, $\Delta \ge 7$ — and with only 3 extra tuples, $\Delta \ge 6$!).
   - With `one agy at a time`, doing a full `write → critique → build → verify` cycle for Tier 2 ($\Delta = 9$) and then throwing away all four lemmas in Tier 3 ($\Delta = 8$) wastes **1–2 full `agy` sessions** (~500–600 disposable LOC).
   - **Fix:** After banking Tier 1 ($\Delta \ge 10$), **skip Tier 2 as a standalone Lean target** and go directly to **Merged Tier 2+3 ($\Delta \ge 8$)** (writing `P8-A`, `P8-B`, `P8-C`, and `|U| = 5` for $\Delta \ge 7$ — or even $\Delta \ge 6$ — directly, assuming those lemmas survive Section (3)'s adversarial check!).

2. **Decouple "paper/Python verification of Tier 3" from "Lean coding" — do NOT jump into Tier 2+3 Lean before a dedicated adversarial paper+script check.**
   - Tier 1 is tiny enough that this review (`PDREV.md`) can audit it completely. Tiers 2–3 (`P8-A`, `P8-B`, `P8-C`, `P8-D`) involve much subtler graph-theoretic claims (e.g., exact `P5`-free, bipartite `T2m` on `(N, R)`, `ExtR3` exhaustion, `M2` finite/algebraic refutation) that were only sketched in `PUSHDOWN_DESIGN.md` (and will be checked in Section (3) below — if any lemma breaks, the Tier 2+3 Lean plan must adjust before spending a build session).

3. **Opportunistically decouple the `< 10–15 min` `cake_lpr` pilots from Lean serialization whenever the memory gate is open.**
   - Deferring the $\Delta = 6$ pilots makes complete sense **if the memory gate is currently closed** (do not wait on it or disturb `W=29`).
   - However, if an open memory-gate window occurs *before* Tiers 2–3 finish Lean verification, running the tiny **$\Delta = 7$ pilot (`< 10 min`, `< 500 MB`)** — and even a **2-leaf canary of $\Delta = 6$ Rank #2 vs. Rank #3 (`< 10 min`)** — opportunistically in that window buys critical architecture information early (specifically: whether $\Delta = 6$ will use Rank #2 `ReducedWitness` or Rank #3 Hybrid Tutte–Berge, which dictates whether $|U| = 5$ should be pushed to $\Delta \ge 6$ right inside the Tier 2+3 Lean module and whether $\Delta = 7$'s fixed-$H[W]$ Lean bridge should be designed generically to cover $\Delta = 6$ Rank #3 as well).

### 1.3 Proposed Better Order

1. **Step 1 (Immediate, Lean-only gate, ~1 session):** Formalize **Tier 1 ($\Delta \ge 10$)** cleanly on top of `LD3` (`P10-A` patch to `CaseU5_Algebra.lean` + new module `CaseU4_K3.lean` for `P10-B`, staying `≤ 260 MB/module`). Banks $\Delta \ge 10$ fast with zero throwaway of `P10-B`.
2. **Step 2 (Immediate after Step 1, Lean-only gate, ~2–3 sessions):** **Skip standalone Tier 2 ($\Delta = 9$)** and formalize **Merged Tier 2+3 ($\Delta \ge 8$)** directly (after fixing any issues found in Section (3) below), pushing `|U| = 5` (`M2_p3weak` + 3-tuple bridge) all the way to **$\Delta \ge 6$** in the same module so it is never touched a third time.
3. **Step 3 (First open memory-gate window — either after Step 2, or opportunistically between Steps 1 and 2 if a gate window opens):** Run the tiny **$\Delta = 7$ 6-leaf residual SAT pilot** (`< 10 min`, `< 500 MB` RSS) AND a **minimal 4-leaf $\Delta = 6$ canary** (2 peak `r₀ = 8` Rank #2 leaves + 2 peak `|U| = 4/3` Rank #3 leaves, `< 10 min`). Both fit easily in a single short window and determine whether $\Delta = 7$'s fixed-$H[W]$ Lean infrastructure should be written generically for $\Delta \in \{6, 7\}$ or $\Delta = 7$ only.
4. **Step 4 ($\Delta = 7$ completion):** Formalize Tier 4 analytical lemmas (`|U| ∈ {0, 1, 4}` for $\Delta = 7$) + certify the `~40–45` tiny fixed-$H[W]$ leaves (`|U| ∈ {2, 3}`), closing **all $\Delta \ge 7$**.
5. **Step 5 ($\Delta = 6$ completion):** Execute the winning $\Delta = 6$ route from Step 3's canary (Rank #2 Enhanced `ReducedWitness` with `(e1)+(e2)+(e2-r9)` + `|U|=5` `n'≤24` cap, OR Rank #3 Hybrid Tutte–Berge reusing Step 4's fixed-$H[W]$ Lean bridge).

*(Note: Any Section (3) refutation of a `P8-*` or `P9-*` lemma will be noted in an addendum at the end of Section (3) if it alters Step 2.)*

---

## (2) Adversarial Line-by-Line Audit of Tier 1 (`P10-A`, `P10-B`) Against `ld3/PROOF_1A.md`

### 2.1 Audit of ALL Uses of $\Delta \ge 11$ in `PROOF_1A.md` (and `PUSHDOWN_DESIGN.md` §D.1)

We audited every single occurrence of $\Delta$, `11`, `5Δ - 10`, and `5Δ - 9` across all 8 sections of [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) (lines 1–535) and cross-checked against the Lean-verified modules in [ld3/src/LD3/](file:///workspace/research/STRC6/ld3/src/LD3/):

| `PROOF_1A.md` Location | Lean Counterpart | Exact $\Delta$ Condition Used | Valid at $\Delta = 10$ Verbatim? | Covered by `D.1`? |
|---|---|---|---|---|
| §1 (lines 57, 61, 65) | `Main.lean:54`, `Sanity.lean` | $5\Delta \ge 10$ ($\Delta \ge 2$); sharpness $H_{3,\Delta}$ needs $\Delta \ge 5$ | **Yes** | Yes |
| §2 Lemma 2.1 (lines 79–82) | `TutteBergeEasy.lean` (`matchingNumber_le_five`) | None ($\Delta$-free) | **Yes** | Yes |
| §3 Prop. 3.1 – Cor. 3.4 (lines 96–162) | `TutteBerge.lean` (`tutte_berge_exists`) | None ($\Delta$-free) | **Yes** | Yes |
| §4 Lemmas 4.1–4.3, Prop. 4.4 (lines 172–221) | `CommonC6.lean` | None ($\Delta$-free; note Lemma 4.3 doesn't even use $H$-independence of $I_0$) | **Yes** | Yes |
| §5 Lemmas 5.1–5.4, Thm. 5.5 (lines 231–305) | `KST.lean:243` (`case_U_le_3` ALREADY takes `hΔ : 10 ≤ Δ`) | $46 \le 5\Delta$ ($|U|=0$), $36 \le 4\Delta$ ($|U|=1$), $27 \le 3\Delta$ ($|U|=2$), $20 \le 2\Delta$ ($|U|=3$) $\iff \Delta \ge 10$ | **Yes** (tight at $|U|=3$: $40 \le 40$) | Yes |
| §6.1 Subcase 4.0 (lines 315–319) | `CaseU4.lean:319–322` | $4\Delta \le 5\Delta - 10 \iff \Delta \ge 10$ | **Yes** (tight: $40 \le 40$) | Yes |
| §6.2 Lemma 6.1(1)–(2) (lines 336–337) | `CaseU4.lean:124–268` (`k3_u4_accounting`) | None ($\Delta$-free) | **Yes** | Yes |
| **§6.2 Lemma 6.1(3) (lines 338, 353–355)** | **`CaseU4.lean:356–358`** | $\Delta + |E(G[U])| + m_{\text{ex}} + e + (3 - |E(C_0)|) \le 12$ forces budget $\le 1$ only for **$\Delta \ge 11$** | **NO — BARRIER #1** (budget $\le 2$ when $|E(C_0)| = 3$ at $\Delta = 10$; becomes $\le 1$ once $|E(C_0)| \le 2$ via **P10-B**) | Yes |
| §6.2 Lemma 6.2 (lines 357–365) | `CaseU4.lean:271–301` (`u4_triple_inter_bound`) | None ($\Delta$-free) | **Yes** | Yes |
| §6.2 Thm. 6.3 Subcase 4.1A (lines 372–374) | `CaseU4.lean:361–457` | $\Delta - 5 \ge 3 \iff \Delta \ge 8$ | **Yes** (gives $|Y| \ge 5 \ge 3$) | Yes |
| §6.2 Thm. 6.3 Subcase 4.1B (lines 376–380) | `CaseU4.lean:458–574` | $\Delta - 7 \ge 3 \iff \Delta \ge 10$ | **Yes** (tight: $|Y| \ge 3$) | Yes |
| §7.1 Lemma 7.1 (lines 392–411) | `CaseU5_Accounting.lean:57–204` (`step4_u5_accounting`) | $5\Delta \ge 10$ ($\Delta \ge 2$) | **Yes** | Yes |
| §7.2 Lemma 7.2 (lines 415–426) | `CaseU5_Accounting.lean:208–412` (ALREADY takes `hΔ : 6 ≤ Δ`) | $\Delta - 5 \ge 1 \iff \Delta \ge 6$ | **Yes** | Yes |
| §7.3 Lemma 7.3 (lines 432–445) | `CaseU5_Accounting.lean:415–491` (ALREADY takes `hΔ : 7 ≤ Δ`) | $\Delta \ge 7$ and $M_a + M_b + 3 \le \Delta + d_c$ | **Yes** (once $M_a + M_b \le d_c + 7$) | Yes |
| §7.3 Lemma 7.4 (lines 447–465) | `CaseU5_Algebra.lean:74–185` (`u5_compl_nbr_sum_bound`) | None ($\Delta$-free) | **Yes** (strengthened by retaining $+|E_{\text{in}}|$ in **P10-A**) | Yes |
| **§7.3 Thm. 7.5 (lines 476, 500)** | **`CaseU5_Algebra.lean:188–578`** | Line 476 proves $M_a + M_b \le d_c + 8$, requiring $d_c + 11 \le d_c + \Delta \iff$ **$\Delta \ge 11$**. Every branch except **Subcase 7B.2(1) middle branch (line 500)** already proves $M_a + M_b \le d_c + 7$. | **NO — BARRIER #2** (fixed by **P10-A**) | Yes |

**Finding on D.1 completeness:** Table D.1 of [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md#L12-L34) is **100% complete and accurate** at $\Delta = 10$. There are **zero** other hidden uses of $\Delta \ge 11$ anywhere in `PROOF_1A.md` or `LD3/*.lean`.

---

### 2.2 Independent Audit of Lemma P10-A (`|U| = 5` Strengthening to $\Delta \ge 10$)

- **Exact Replacement Point in `PROOF_1A.md`:**
  1. Strengthens **Lemma 7.4** ([PROOF_1A.md lines 447–465](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L447-L465)) by keeping $+|E_{\mathrm{in}}|$ on line 460 instead of dropping $|E_{\mathrm{in}}| \ge 0$.
  2. Strengthens **Theorem 7.5** ([PROOF_1A.md lines 467–511](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L467-L511)), lowering target inequality line 476 from $M_a + M_b \le d_c + 8$ to $M_a + M_b \le d_c + 7$ (requiring only $\Delta \ge 10$ in Lemma 7.3) and tightening line 500 (`Subcase 7B.2(1)`, middle branch $f(a) < f(c) \le f(b)$).

- **Precise Restatement of P10-A (Two Parts):**
  - **Part (a) [Strengthened Lemma 7.4]:** Under the setup of Lemma 7.1 ($|U| = 5$, $d_x = |N_G(x) \cap U|$, $\bar{d}_x = 4 - d_x$, $e_x \in \mathbb{N}$, $f(x) = d_x + e_x$, $m_G = 10 - |E(G[U])|$, $e + 1 \le m_G$), for any $c \in U$ with $N := N_{\overline{G[U]}}(c)$, $|N| = \bar{d}_c \in \{2, 3, 4\}$, and $E_{\mathrm{in}} := E(\overline{G[U]}[N])$,
    $$\sum_{x \in N} f(x) + e_c + |E_{\mathrm{in}}| + 1 \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}.$$
  - **Part (b) [Strengthened Theorem 7.5 Bound]:** Under the same setup, if $B := \{x \in U : \bar{d}_x \ge 2\} \neq \emptyset$, $c \in B$ minimizes $e_c$ over $B$, and $a, b \in N := N_{\overline{G[U]}}(c)$ are distinct vertices achieving the two smallest values of $f$ on $N$ with $f(a) \le f(b)$, then setting $M_a := \max(f(c), f(a))$ and $M_b := \max(f(c), f(b))$,
    $$M_a + M_b \le d_c + 7.$$

- **Line-by-Line Proof Verification:**
  1. **Sign check on $|E_{\mathrm{in}}|$ in Part (a):** Partitioning $E(\overline{G[U]}) = E_c \sqcup E_{\mathrm{in}} \sqcup E_{\mathrm{cross}} \sqcup E_{\mathrm{out}}$ gives $m_G = \bar{d}_c + |E_{\mathrm{in}}| + |E_{\mathrm{cross}}| + |E_{\mathrm{out}}|$ and $\sum_{x \in N} \bar{d}_x = \bar{d}_c + 2|E_{\mathrm{in}}| + |E_{\mathrm{cross}}|$. Thus $\sum_{x \in N} \bar{d}_x + |E_{\mathrm{out}}| = m_G + |E_{\mathrm{in}}|$. Adding $\sum_{x \in N} d_x$ to both sides and using $d_x + \bar{d}_x = 4$ gives
     $$\sum_{x \in N} d_x + m_G + |E_{\mathrm{in}}| = 4\bar{d}_c + |E_{\mathrm{out}}| \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}.$$
     Adding $\sum_{x \in N} e_x + e_c + 1 \le e + 1 \le m_G$ and canceling $m_G$ yields $\sum_{x \in N} f(x) + e_c + |E_{\mathrm{in}}| + 1 \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}$. *(Lean note: in `CaseU5_Algebra.lean`, `nonEdgeCount G N N = 2 * |E_in|` is already computed on lines 139 and 147, so stating `2 * (∑ f) + 2 * e_c + nonEdgeCount G N N + 2 ≤ 8 * N.card + 2 * (4 - N.card).choose 2` avoids integer division by $2$ entirely!)* **VERIFIED.**
  2. **All other branches of Theorem 7.5 already prove $M_a + M_b \le d_c + 7$:**
     - `7B.1(1)` ($\bar{d}_c = 2, d_c = 2$): $8 \le 9$; `7B.1(2)` ($\bar{d}_c = 3, d_c = 1$): $7 \le 8$; `7B.1(3)` ($\bar{d}_c = 4, d_c = 0$): $7 \le 7$;
     - `7B.2(1)` line 499 ($f(c) \le f(a)$): $8 \le 9$; line 501 ($f(b) < f(c)$): $6 \le 9$;
     - `7B.2(2)` ($\bar{d}_c = 3, d_c = 1$): $7, 7, 4 \le 8$;
     - `7B.2(3)` ($\bar{d}_c = 4, d_c = 0$): $7, 6, 2 \le 7$.
     **VERIFIED.**
  3. **Critical branch `7B.2(1)` middle (`|B| ≥ 2`, $\bar{d}_c = 2$, $d_c = 2$, $N = \{a, b\}$, $f(a) < f(c) \le f(b)$):** Part (a) gives $f(a) + f(b) + e_c + |E_{\mathrm{in}}| \le 8$, and $M_a + M_b = (2 + e_c) + f(b)$.
     - *If $f(a) \ge 1$:* $f(b) + e_c \le 8 - f(a) - |E_{\mathrm{in}}| \le 7$, so $M_a + M_b = 2 + e_c + f(b) \le 9 = d_c + 7$.
     - *If $f(a) = 0$:* Since $d_a, e_a \in \mathbb{N}$, $d_a = 0$ and $e_a = 0$. Then $\bar{d}_a = 4 - 0 = 4 \ge 2 \implies a \in B$, so minimality of $e_c$ on $B$ forces $e_c \le e_a = 0$ (hence $e_c = 0$). Also $d_a = 0$ and $b \in N \setminus \{a\} \subseteq U \setminus \{a\}$ imply $ab \notin E(G)$, so $ab \in E_{\mathrm{in}}$ and $|E_{\mathrm{in}}| = 1$. Plugging $f(a) = e_c = 0$ and $|E_{\mathrm{in}}| = 1$ into $f(a) + f(b) + e_c + |E_{\mathrm{in}}| \le 8$ gives $f(b) \le 7$, so $M_a + M_b = 2 + 0 + f(b) \le 9 = d_c + 7$. **VERIFIED.**
  4. **Trigger check in Lemma 7.3 at $\Delta \ge 10$:** $M_a + M_b + 3 \le d_c + 10 \le d_c + \Delta$ and $\Delta \ge 10 \ge 7$, so Lemma 7.3 fires verbatim and invokes `P3_weak_C6`. **VERIFIED.**

- **Independent Brute-Force Check (`/tmp/pdrev/verify_p10a.py`):**
  - Enumerated **all $2^{10} = 1{,}024$ labeled 5-vertex graphs $G[U]$** and **all $205{,}184$ labeled $(G[U], e)$ tuples** (`100` with $B = \emptyset$, `205,084` with $B \neq \emptyset$), checking **every** minimizer $c \in B$ and **every** tie-breaking pair $(a, b)$:
    - Exact identity $\sum_{x \in N} d_x + m_G + |E_{\mathrm{in}}| = 4\bar{d}_c + |E_{\mathrm{out}}|$: **0 failures** across all $5{,}120$ pairs.
    - Violations of $M_a + M_b \le d_c + 7$: **0** (`exact max = 7`, attained tightly in `7B.1(3)` and in `7B.2(1)` Case 2 where $f(a) = 0$ hits `21,840` times and achieves margin `7` on `240` tuples).
    - Lemma 7.3 arithmetic at $\Delta = 10$ across all valid $(d_c, M_a, M_b)$: **ALL PASS**.

- **Verdict on P10-A:** **VERIFIED (100% sound; zero gaps).**

---

### 2.3 Independent Audit of Lemma P10-B (`|U| = 4`, $K_3$-Killer to $\Delta \ge 7$, Closing $\Delta \ge 10$)

- **Exact Replacement Point in `PROOF_1A.md`:**
  - Inserted at the start of **§6.2 Subcase 4.1** ([PROOF_1A.md lines 321–355](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L321-L355), `LD3/CaseU4.lean:325–358`) immediately after extracting the unique nontrivial component $C_0$ of $H - U$ ($|V(C_0)| \in \{2, 3\}$, $|E(H[C_0])| \le 3$, $E(H - U) = E(H[C_0])$):
    - *If $|E(H[C_0])| = 3$:* then $|V(C_0)| = 3$ and $H[C_0] \cong K_3$, so **Lemma P10-B** directly yields $|E(H)| \le \max(2\Delta + 10, \Delta + 18, 25) \le 5\Delta - 10$ (for all $\Delta \ge 7$, hence $\Delta \ge 10$).
    - *If $|E(H[C_0])| \le 2$:* then Lemma 6.1(2) (`|E(H)| + |E(G[U])| + m_ex + e = 4Δ + |E(C_0)|`) combined with $|E(H)| + 9 \ge 5\Delta$ and $\Delta \ge 10$ gives
      $$\Delta + |E(G[U])| + m_{\mathrm{ex}} + e + (2 - |E(H[C_0])|) \le 11 \implies |E(G[U])| + e \le 1,$$
      after which **Subcase 4.1A** ($\Delta \ge 8$) and **Subcase 4.1B** ($\Delta \ge 10$) of Theorem 6.3 apply **verbatim**.

- **Precise Restatement of P10-B (Explicitly Fixing Two Omitted/Sloppy Details from `PUSHDOWN_DESIGN.md` / `LARGE_DELTA_OUTLINE_v2.md`):**
  > Let $\Delta \ge 7$ (in particular $\Delta \ge 10$), let $G = (V, E)$ be a finite simple $C_6$-free graph with $\Delta(G) \le \Delta$, let $S \subseteq E(G)$ be a strong clique of $G$, and let $H := (V, S)$ be its ambient spanning subgraph on $V$. Suppose $U, C_0 \subseteq V$ are disjoint sets with $|U| = 4$, $|C_0| = 3$, $H[C_0] \cong K_3$, and **$E(H - U) = E(H[C_0])$** (equivalently, setting $I_0 := V \setminus (U \cup C_0)$, no edge of $H$ has both endpoints in $I_0$ or crosses between $C_0$ and $I_0$; arbitrary non-$H$ edges of $G$ are allowed everywhere). Then
  > $$|E(H)| \le \max(2\Delta + 10,\; \Delta + 18,\; 25) \le 5\Delta - 10.$$
  *(Note: `PUSHDOWN_DESIGN.md` lines 52–54 did not explicitly state the essential hypothesis $E(H - U) = E(H[C_0])$, which is required for the edge count, and `LARGE_DELTA_OUTLINE_v2.md` line 395 wrote $I_0 := V(H) \setminus (U \cup C_0)$ instead of the Finding F7 ambient complement $V \setminus (U \cup C_0)$. Both hold automatically in `PROOF_1A.md` §6.2 and must be stated explicitly in `PROOF_1B_D10.md`.)*

- **Line-by-Line Verification of Claims A–D and the Edge Count (Including Non-$H$ Edges and Isolated Vertices of $H$):**
  Write $C_0 = \{p, q, r\}$ ($p, q, r$ pairwise distinct, $pq, qr, rp \in E(H) = S$), $I_0 := V \setminus (U \cup C_0)$, $N_u^0 := N_H(u) \cap I_0$, $S_u^0 := N_G(u) \cap I_0$, $C_u := N_G(u) \cap C_0$, and $U_{\ge 2} := \{u \in U : |N_u^0| \ge 2\}$.
  1. **Claim A ($u \in U_{\ge 2} \implies C_u \neq \emptyset$):** If $C_u = \emptyset$, then for each $w \in N_u^0$, strong-cliquehood between $\{u, w\} \in S$ and each of $\{p, q\}, \{q, r\}, \{r, p\} \in S$ (all vertex-disjoint from $\{u, w\}$ since $U, C_0, I_0$ are pairwise disjoint) forces $N_G(w) \cap C_0$ to cover all 3 edges of $K_3$, so $|N_G(w) \cap C_0| \ge 2$. Picking distinct $w_1, w_2 \in N_u^0$, $p' \in N_G(w_1) \cap C_0$, $q' \in (N_G(w_2) \cap C_0) \setminus \{p'\}$, and the third vertex $r' \in C_0 \setminus \{p', q'\}$ gives the simple 6-cycle $(u, w_1, p', r', q', w_2, u)$ in $G$ (6 pairwise distinct vertices across $U, I_0, C_0$). **VERIFIED.**
  2. **Claim B ($u \in U_{\ge 2}, C_u = \{p\} \implies \exists!\, q_u \in \{q, r\}\ \forall w \in N_u^0,\ N_G(w) \cap \{q, r\} = \{q_u\}$):** For every $w \in N_u^0$, strong-cliquehood between $\{u, w\}$ and $\{q, r\}$ with $uq, ur \notin E(G)$ forces $N_G(w) \cap \{q, r\} \neq \emptyset$. For any distinct $w_1, w_2 \in N_u^0$, we cannot have $w_1 q \in E(G)$ and $w_2 r \in E(G)$, else $(u, w_1, q, p, r, w_2, u)$ is a simple $C_6$ in $G$ (all 6 vertices pairwise distinct across $U, I_0, C_0$). Fixing $w_0 \in N_u^0$ with a neighbor $q_u \in \{q, r\}$ and letting $r_u$ be the other vertex of $\{q, r\}$, every $w \in N_u^0 \setminus \{w_0\}$ (nonempty as $|N_u^0| \ge 2$) avoids $r_u$ and hence hits $q_u$; applying the same to $(w_1, w_0)$ for any $w_1 \in N_u^0 \setminus \{w_0\}$ shows $w_0$ also avoids $r_u$. *(Unifies both subcases of `LARGE_DELTA_OUTLINE_v2` cleanly!)* **VERIFIED.**
  3. **Claim C ($U_{\ge 2}$ is a clique in $G[U]$):** Let $u, v \in U_{\ge 2}$ be distinct and suppose $uv \notin E(G)$. Lemma 4.3(2) on $U$ and $I_0$ ($U \cap I_0 = \emptyset$) gives $|N_u^0 \setminus S_v^0| \le 1$ or $|N_v^0 \setminus S_u^0| \le 1$; since $|N_u^0|, |N_v^0| \ge 2$, in either case $S_u^0 \cap S_v^0 \neq \emptyset$. Pick any $x \in S_u^0 \cap S_v^0 \subseteq I_0$. By Claim A, $|C_u|, |C_v| \ge 1$.
     - *If $|C_u \cup C_v| \ge 2$:* there exist distinct $p' \in C_u$ and $q' \in C_v$ (pick $p' \in C_u, q' \in C_v \setminus \{p'\}$ if $|C_v| \ge 2$, else $q'$ the unique element of $C_v$ and $p' \in C_u \setminus \{q'\}$). With $r' \in C_0 \setminus \{p', q'\}$, $(u, p', r', q', v, x, u)$ is a simple $C_6$ in $G$.
     - *If $|C_u \cup C_v| = 1$:* $C_u = C_v = \{p\}$. By Claim B on $v$, pick $q_v \in C_0 \setminus \{p\}$ adjacent in $G$ to all of $N_v^0$. Since $|N_v^0| \ge 2$, pick $y \in N_v^0 \setminus \{x\}$. Then $(u, x, v, y, q_v, p, u)$ is a simple $C_6$ in $G$ ($u \neq v \in U$, $x \neq y \in I_0$, $q_v \neq p \in C_0$; every edge lies in $E(G)$, and note this works **without** the WLOG $|A| \le 1$ swap in `LARGE_DELTA_OUTLINE_v2`, and even if $x$ were isolated in $H$!). **VERIFIED.**
  4. **Claim D:**
     - *(D1) Distinct $u_1, u_2 \in U_{\ge 2} \implies |C_{u_1} \cup C_{u_2}| \ge 2$:* Otherwise $C_{u_1} = C_{u_2} = \{p\}$; by Claim B there exist $q_1, q_2 \in C_0 \setminus \{p\}$ with $x q_1 \in E(G)$ for all $x \in N_{u_1}^0$ and $y q_2 \in E(G)$ for all $y \in N_{u_2}^0$. Pick $x \in N_{u_1}^0$ and $y \in N_{u_2}^0 \setminus \{x\}$ (valid since $|N_{u_1}^0|, |N_{u_2}^0| \ge 2$). If $q_1 = q_2$, $(u_1, p, u_2, y, q_1, x, u_1)$ is a simple $C_6$ in $G$; if $q_1 \neq q_2$, then $q_1 q_2 \in E(H) \subseteq E(G)$ and $u_1 u_2 \in E(G)$ (Claim C), so $(u_1, x, q_1, q_2, y, u_2, u_1)$ is a simple $C_6$ in $G$. **VERIFIED.**
     - *(D2) $|U_{\ge 2}| \le 2$:* If distinct $u_1, u_2, u_3 \in U_{\ge 2}$ exist, pick distinct $p' \in C_{u_1}, q' \in C_{u_2}$ by (D1) and $r' \in C_0 \setminus \{p', q'\}$; Claim C gives $u_2 u_3, u_3 u_1 \in E(G)$, forming $C_6 = (u_1, p', r', q', u_2, u_3, u_1)$. **VERIFIED.**
     - *(D3) $|U_{\ge 2}| = 2 \implies \forall w \in U \setminus U_{\ge 2},\ |N_G(w) \cap C_0| \le 2$:* Write $U_{\ge 2} = \{u_1, u_2\}$, pick distinct $p' \in C_{u_1}, q' \in C_{u_2}$ by (D1) and $r' \in C_0 \setminus \{p', q'\}$. If $|N_G(w) \cap C_0| = 3$, then $w q', w r' \in E(G)$ and Claim C gives $u_1 u_2 \in E(G)$, forming $C_6 = (u_1, u_2, q', w, r', p', u_1)$. **VERIFIED.**
  5. **Edge count:** Let $W := U \setminus U_{\ge 2}$. Because $V = U_{\ge 2} \sqcup W \sqcup C_0 \sqcup I_0$ and $E(H - U) = E(H[C_0])$, every edge of $H$ either touches $U_{\ge 2}$ ($\le |U_{\ge 2}|\Delta$) or lies in $H - U_{\ge 2}$, where edges partition disjointly into $E(H[W])$ ($\le \binom{|W|}{2}$), $E_H(W, C_0)$ ($\le |W| \cdot 2$ if $|U_{\ge 2}| = 2$ by (D3), else $\le |W| \cdot 3$), $E_H(W, I_0)$ ($\le |W| \cdot 1$ by definition of $U_{\ge 2}$), and $E(H[C_0])$ ($= 3$):
     - $|U_{\ge 2}| = 2, |W| = 2$: $|E(H)| \le 2\Delta + 1 + 4 + 2 + 3 = 2\Delta + 10 \le 5\Delta - 10$ ($\Delta \ge 7$);
     - $|U_{\ge 2}| = 1, |W| = 3$: $|E(H)| \le \Delta + 3 + 9 + 3 + 3 = \Delta + 18 \le 5\Delta - 10$ ($\Delta \ge 7$);
     - $|U_{\ge 2}| = 0, |W| = 4$: $|E(H)| \le 0 + 6 + 12 + 4 + 3 = 25 \le 5\Delta - 10$ ($\Delta \ge 7$).
     *(Note: do NOT double-count $E(H[W])$ via $\sum_{w \in W} \deg_{H - U_{\ge 2}}(w)$, which would weaken $\Delta + 18, 25$ to $\Delta + 21, 31$ and lose $\Delta = 7, 8$; use `card_edgeFinset_add_induce_eq` on $W \subseteq V \setminus U_{\ge 2}$ to get the exact partition.)* **VERIFIED.**

- **Independent Brute-Force Check (`/tmp/pdrev/verify_p10b.py`):**
  - Encoded exact $C_6$-freeness + strong-cliquehood with **completely free non-$H$ $G$-edges everywhere** in PySAT (`Glucose4`) and verified UNSAT for Claim A (`n=6`), Claim B (`n=6`), Claim C across all 3 neighborhood-overlap sizes `0, 1, 2` (`n=9, 8, 7`), Claim D1 across all 3 overlap sizes `0, 1, 2` (`n=9, 8, 7`), Claim D2 (`n=6`), and Claim D3 (`n=6`): **10 / 10 PROVED (UNSAT)**.
  - Verified P10-B arithmetic for $\Delta \in [7, 19]$ and Subcases 4.1A/4.1B at $\Delta = 10$ across all $c \in \{0,1,2,3\}^3$ (`min |Y| = 5` in 4.1A, `min |Y| = 3` in 4.1B): **ALL PASS**.

- **Verdict on P10-B:** **VERIFIED (sound down to $\Delta \ge 7$; two minor presentation fixes needed in `PROOF_1B_D10.md`: state $E(H - U) = E(H[C_0])$ explicitly and use $I_0 = V \setminus (U \cup C_0)$).**

---

## (3) Adversarial Audit of Tier 2 (`P9-A..D`) and Tier 3 (`P8-A..D`)

All 8 lemmas were independently re-derived and stress-tested via `/tmp/pdrev/verify_p9_p8.py` and `/tmp/pdrev/verify_p9c_p8b_detail.py` (exact SAT for bipartite $P_5$-avoidance, brute-force $P_5$-free graphs up to $d = 6$, all $2^{10}$ labeled 5-vertex graphs, and all $2^6$ labeled 4-vertex graphs — NOT relying on `/tmp/d6crit/`). Two concrete bugs were caught in [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md), both repairable in 1 line while preserving the final $\Delta \ge 8$ theorem.

### Summary Table

| Lemma | Scope | Flag | Reason / Findings |
|---|---|---|---|
| **P9-A** | $\|U\| = 0$, $\Delta = 9$ (Lemma R4: $n \le 11 \implies \|E(F)\| \le 33$) | **VERIFIED** | Connected $P_5$-free on $m \ge 5$ has no $C_{\ge 4}$ and no two triangles ($\le m$ edges $\implies \|E(F[N])\| \le \lfloor 3d/2 \rfloor$); $K_{3,3}$-free double counting $\sum_{w \in N} \binom{\deg_R(w)}{2} \le 2\binom{\|R\|}{2}$ gives exact bounds $33, 31, 31, 25 \le 33$ at $d = 7..10$ (and $\lfloor 66/2 \rfloor = 33$ for $d \le 6$); $h' = (0, 3, 10, 17, 26, 33)$ is superadditive on partitions of $\le 5$, giving $\|E(H)\| \le 33 \le 35$. |
| **P9-B** | $\|U\| = 3$, $\Delta = 9$ (Lemma R3: $K_5, K_5 - e, K_5 - 2K_2$) | **VERIFIED** | Independently verified all 3 graphs have $10/10$ Hamiltonian-$P_5$ pairs and $\alpha(C_0) \le 2$, forcing $\|N_G(v) \cap V(C_0)\| \le 1$ for $v \notin V(C_0)$ and no external $H$-edge $uw$ strongly adjacent to $C_0$. Thus $V(C_0)$ is a 5-vertex cover with $m_G \le 2$ ($e \le 1$); Step 4 + Step 5 contradict $S_u \cap S_v = \emptyset$ for all $\Delta \ge 5$ (even simpler: $m_G = 0 \implies e + 1 \le 0$ immediately; $m_G = 2$ forces $G[W] = K_5 - 2K_2$ with a non-edge having $e_u = e_v = 0$). Remaining components have $\le 8$ edges ($3(9) + 8 = 35$). |
| **P9-C** | $\|U\| = 4, \|E(C_0)\| \le 2$, $\Delta = 9$ (Pure `P3_weak`) | **WRONG** *(proof sketch false; statement true & fixable)* | The theorem claim (`0` survivors under pure `P3_weak` at $\Delta = 9$) is **TRUE** across all 64 labeled 4-vertex graphs. **However**, the claimed proof rule in [PUSHDOWN_DESIGN.md line 73](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md#L73) — *"choosing a min-$(c_x + e_x)$ center $c$ in $\overline{G[U]}$"* — is **FALSE**: it fails on **`294` labeled tuples** (counterexample: $G[U] = P_3$ `0-1-2` $\sqcup \{3\}$, $e = (0,0,0,0)$, $c = (3,3,3,0)$: min-$(c_x+e_x)$ center `3` yields triple-intersection bound $4 + 4 - 9 = -1 < 1$). **Fix:** choosing $c \in B$ to minimize $e_c$ and break ties by **maximizing** $d_c + c_c$ (with two smallest-$g$ non-neighbors $a, b$) has **`0` failures** across all labeled tuples (`/tmp/pdrev/verify_p9c_p8b_detail.py`) and achieves $\max(M_a + M_b - d_c - c_c) = 4$, which in fact closes `P9-C` via pure $K_{3,3}$ ($9 - 4 - 2 = 3 \ge 3$)! |
| **P9-D** | $\|U\| = 5$, $\Delta = 9$ (`M1` + $P_3$-in-$K_4$ / `M2_p3weak`) | **VERIFIED** | Exhaustive check over all $1{,}024$ labeled 5-vertex graphs / `205,184` tuples confirms `Ham + P3_weak` leaves ONLY the `20` labeled (`4` canonical) tuples of $K_4 \sqcup \{4\}$ with $e = (0,1,1,1,0)$, all killed for $\Delta \ge 6$ by the 3-line $P_3$-in-$K_4$ cycle $4 - x - a - w - b - y - 4$; `M2_p3weak` leaves `0` survivors. |
| **P8-A** | $\|U\| \in \{0, 1, 2\}$, $\Delta = 8$ ($\|E(F)\| \le 14, 22, 30$ for $n \le 7, 9, 11$) | **WRONG** *(intermediate `T2m` formula false; theorem true after 1-line fix)* | Tool (1) ($\mathrm{ex}(d, P_5) = 6\lfloor d/4 \rfloor + \binom{d \bmod 4}{2}$, brute-force verified for $d \le 6$ + valid connected-component proof for all $d$) and Tool (3) ($\|R\|=1$ $P_3$-avoidance at $(7, 5, \deg_N(r) \ge 4)$ and $(9, 7, \deg_N(r) = 7)$) are **VERIFIED**. **HOWEVER**, Tool (2)'s bipartite formula in [PUSHDOWN_DESIGN.md line 89](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md#L89), $e(N, R) \le \max_{q, s}(s + \min(2, d - s)(\|R\| - q))$, is **FALSE**: at $d - s = 0$, it sets $\min(2, 0) = 0$, falsely prohibiting degree-$1$ vertices $r \in R_1$ from having an edge into $N$ (a $w_1 - r_1 - w_2 - r_2 - w_3$ $P_5$ requires $\deg_N(r_1), \deg_N(r_2) \ge 2$!). Exact SAT (`/tmp/pdrev/verify_p9_p8.py`) exhibits **3 counterexamples**: $(d=4, \|R\|=2) \to \text{PD}=4$ vs. exact $= \mathbf{5}$; $(d=6, \|R\|=2) \to \text{PD}=6$ vs. exact $= \mathbf{7}$; $(d=8, \|R\|=2) \to \text{PD}=8$ vs. exact $= \mathbf{9}$ (connect $r_1$ to all $d$ vertices of $N$ and $r_2$ to $1$ vertex of $N$). **1-line fix:** replace $\min(2, d - s)$ with `(2 if d - s ≥ 2 else 1)` (for $d \ge 1$; proved in 5 lines since $d - s \le 1 \implies R_2 = \emptyset$ while $R_{\le 1}$ still contributes $\le 1$ per vertex). This corrected formula matches exact SAT maxima on every $(d, \|R\|)$ for $n \in \{7, 9, 11\}$, and the final bounds **still hold**: $n=7, d=4$ saved by $\lfloor 28/2 \rfloor = 14$; $n=9, d=6$ gives $21 \le 22$; $n=11, d=8$ tightens from $29$ to **$30 \le 30$**; $h'' = (0, 3, 10, 14, 22, 30)$ remains superadditive. *(Caution: Tier 4's $\Delta = 7$ bounds reused the buggy `max_e_NR` script and must be re-checked with the fixed formula.)* |
| **P8-B** | $\|U\| = 3$, $\Delta = 8$ (`ExtR3` + last two 7-edge graphs) | **VERIFIED** *(for $\Delta \ge 7$; $\Delta = 6$ tagline relies on unaudited 3-tuple bridge)* | Independently enumerated all $2^{10}$ 5-vertex graphs: exactly **8** non-isomorphic graphs have $\|E\| \ge 7$, and **6 of 8** (all four with $\|E\| \ge 8$ plus `[2,2,3,3,4]` and `[2,3,3,3,3]`) admit **0** feasible $(S_u, S_w)$ pairs avoiding (i) $P_5$ in $S_u$ or $S_w$, (ii) $P_4$ between distinct $a \in S_u, b \in S_w$, (iii) uncovered edge in $C_0$. Thus $V(C_0)$ is a 5-vertex cover, reducing to $\|U\| = 5$ (verified for $\Delta \ge 7$ by `P8-D`; note the *"ALL $\Delta \ge 6$"* claim additionally depends on the 3-tuple bridge closure in `LARGE_DELTA_OUTLINE_v2` §3.1, not audited here). For the two remaining 7-edge graphs at $\|U\| = 3, \Delta = 8$, exact accounting forces $\|E(G[U])\| = m_{\text{ex}} = e = 0$; exact $P_5$-pair checks (`/tmp/pdrev/verify_p9c_p8b_detail.py`) confirm $K_2 \vee \overline{K_3}$ forces $c_{u_i} \le 3$ ($\implies K_{3,3}$) and $K_4 + \text{pendant}$ forces $c_{u_i} \le 4$ with unique size-4 set $K_4$ (so $c_{u_3} = 4 \implies c_{u_1}, c_{u_2} \le 1 \implies$ `P3_weak` at $u_1$). Multi-component / $\|V(C_0)\| \le 4$ cases have $\le 6$ edges ($24 + 6 = 30$). |
| **P8-C** | $\|U\| = 4, \|E(C_0)\| \le 2$, $\Delta = 8$ (`M2` closure) | **VERIFIED** *(computationally; algebraic/witness Lean proof still needed)* | All 4 `M2` patterns (`P3_weak`, `P3+u`, `2K2`, `comp_tri`) are sound on $I_0$ ($r_x^{C_0} \ge 0$ helps), and exhaustive check across all 64 labeled 4-vertex graphs confirms **`0` survivors** at $\Delta = 8$ (`308` labeled survivors under `P3_weak` alone). *Lean gap:* `PUSHDOWN_DESIGN.md` provides no algebraic proof; Lean formalization needs a 7-graph case split with symbolic witness rules rather than brute kernel `decide`. |
| **P8-D** | $\|U\| = 5$, $\Delta = 8$ (`M2_p3weak`, also $\Delta = 7$) | **VERIFIED** *(computationally; algebraic/witness Lean proof still needed)* | All 5 `M2_p3weak` patterns (`Ham`, `P3_weak`, `P3+u`, `2K2`, `comp_tri`) are sound on $I = V \setminus U$, and exhaustive check across all $1{,}024$ labeled 5-vertex graphs / `205,184` tuples confirms **`0` survivors** at $\Delta = 9, 8, 7$. *Lean gap:* same as `P8-C` — `205,184` tuples cannot go through kernel `decide` under the `250 MB` Lean gate; a Lean proof needs an algebraic/structural classification or a small canonical-graph witness scheme. |

### Post-Audit Addendum to Item (1)

Both bugs found in Section (3) (`P8-A`'s `T2m` formula and `P9-C`'s center rule) have 1-line fixes, and every Tier 3 conclusion (`P8-A`–`P8-D`) stands once `P8-A` is fixed. This **reinforces** Section (1)'s recommendation:
1. Land **Tier 1 ($\Delta \ge 10$)** in Lean immediately (100% pure algebra, zero graph enumeration, verified airtight in Section (2));
2. Before writing Lean for **Merged Tier 2+3 ($\Delta \ge 8$)**, write a short paper/design spec incorporating the corrected `P8-A` formula (`2 if d - s ≥ 2 else 1`) and designing symbolic/algebraic (non-`decide`) proofs for `P8-C` (7 graphs) and `P8-D` (34 graphs) so every Lean module stays safely inside the `~250 MB` gate.

---

## (4) Precise Statement List for Paper Proof `PROOF_1B_D10.md` (Tier 1: $\Delta \ge 10$)

### 4.1 Reused Verbatim from `ld3/PROOF_1A.md` (Zero Mathematical Changes)

- **§1.1 & §1.3:** Definitions of $G, \Delta(G)$, $C_6$-freeness, strong clique $S$, ambient spanning subgraph $H := (V, S)$ (Finding F7), $\mu(H)$, $t_C := \lfloor |V(C)| / 2 \rfloor$, and sharpness witness $H_{3, \Delta}$ (already valid for all $\Delta \ge 5$; at $\Delta = 10$, $|V| = 35$ and $|S| = 40 = 5(10) - 10$).
- **§2–§4:** Lemma 2.1 (`matchingNumber_le_five`, $\mu(H) \le 5$), Theorem 3.3 & Corollary 3.4 (`tutte_berge_exists`, $|U| + \sum_{C} t_C = \mu(H) \le 5$), Lemma 4.1 (`K33_contains_C6`), Lemma 4.2 (`P3_weak_C6`), Lemma 4.3 (`step5_bipartite_C6_common_nbrs`), Proposition 4.4 (`card_inter_tri_bound`).
- **§5:** Lemmas 5.1–5.4 and **Theorem 5.5** (`case_U_le_3` — already stated and Lean-verified for $\Delta \ge 10$, resolving $|U| \in \{0, 1, 2, 3\}$ verbatim).
- **§6 (partial):** Lemma 6.1(1)–(2) (`k3_u4_accounting`) and Lemma 6.2 (`u4_triple_inter_bound`).
- **§7 (partial):** Lemma 7.1 (`step4_u5_accounting`), Lemma 7.2 (`case_U5_compl_maxdeg_le_one`, already $\Delta \ge 6$), and Lemma 7.3 (`u5_p3weak_trigger`, already $\Delta \ge 7$).

### 4.2 New / Strengthened Lemmas and Theorems for `PROOF_1B_D10.md`

Throughout below, $G = (V, E)$ is a finite simple $C_6$-free graph with $\Delta(G) \le \Delta$, $S \subseteq E(G)$ is a strong clique of $G$, and $H := (V, S)$ is its ambient spanning subgraph on $V$ ($H \le G$).

#### Part A — $|U| = 4$ $K_3$-Killer (Recommended Lean Module: `LD3/CaseU4_K3.lean`)

1. **Lemma B1 (`exists_unique_comp_k3_or_le_two` — Structural Dichotomy at $\sum t_C = 1$):**
   - *Hypotheses:* $U \subseteq V$, $\sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = 1$.
   - *Conclusion:* There exists $C_0 \subseteq V$ such that:
     1. $U \cap C_0 = \emptyset$, $|C_0| \le 3$, $|E(H[C_0])| \le 3$, and $|E(H - U)| = |E(H[C_0])|$;
     2. every edge $xy \in E(H)$ with $x \notin U$ and $y \notin U$ satisfies $x \in C_0 \land y \in C_0$ (equivalently, setting $I_0 := V \setminus (U \cup C_0)$, no $H$-edge lies in $I_0$ or crosses between $C_0$ and $I_0$);
     3. either $|E(H[C_0])| \le 2$, OR there exist pairwise distinct $p, q, r \in V$ such that $C_0 = \{p, q, r\}$ and $pq, qr, rp \in E(H)$ (i.e., $H[C_0] \cong K_3$).

2. **Lemma B2 (`u4_k3_claimA_nonempty_C0_nbr` — P10-B Claim A):**
   - *Hypotheses:* $G$ $C_6$-free, $S$ strong clique, $H = (V, S)$, $U, C_0 \subseteq V$ disjoint, $p, q, r \in V$ pairwise distinct with $C_0 = \{p, q, r\}$ and $pq, qr, rp \in E(H)$, $I_0 := V \setminus (U \cup C_0)$, and $u \in U$ with $|N_H(u) \cap I_0| \ge 2$.
   - *Conclusion:* $N_G(u) \cap C_0 \neq \emptyset$ (i.e., $|N_G(u) \cap C_0| \ge 1$).

3. **Lemma B3 (`u4_k3_claimB_unique_C0_nbr` — P10-B Claim B):**
   - *Hypotheses:* Same as Lemma B2, with $u \in U$, $|N_H(u) \cap I_0| \ge 2$, and $N_G(u) \cap C_0 = \{p\}$ (for $p \in C_0$, writing $C_0 = \{p, q, r\}$).
   - *Conclusion:* There exists $q_u \in \{q, r\}$ such that for every $w \in N_H(u) \cap I_0$, $w q_u \in E(G)$ (in fact $N_G(w) \cap \{q, r\} = \{q_u\}$).

4. **Lemma B4 (`u4_k3_claimC_Uge2_clique` — P10-B Claim C):**
   - *Hypotheses:* Same as Lemma B2; define $U_{\ge 2} := \{u \in U : |N_H(u) \cap I_0| \ge 2\}$. Let $u, v \in U_{\ge 2}$ be distinct.
   - *Conclusion:* $uv \in E(G)$.

5. **Lemma B5 (`u4_k3_claimD_pair_distinct_C0_nbrs` — P10-B Claim D1):**
   - *Hypotheses:* Same as Lemma B4; let $u_1, u_2 \in U_{\ge 2}$ be distinct.
   - *Conclusion:* There exist distinct $p', q' \in C_0$ with $p' \in N_G(u_1) \cap C_0$ and $q' \in N_G(u_2) \cap C_0$.

6. **Lemma B6 (`u4_k3_claimD_card_le_two_and_other_le_two` — P10-B Claims D2 & D3):**
   - *Hypotheses:* Same as Lemma B4.
   - *Conclusion:*
     1. $|U_{\ge 2}| \le 2$;
     2. if $|U_{\ge 2}| = 2$, then for every $w \in U \setminus U_{\ge 2}$, $|N_G(w) \cap C_0| \le 2$ (consequently $|N_H(w) \cap C_0| \le 2$).

7. **Theorem B7 (`case_U_eq_4_k3_killer` — Lemma P10-B, valid for all $\Delta \ge 7$):**
   - *Hypotheses:* $\Delta \ge 7$, $G$ finite simple $C_6$-free with $\Delta(G) \le \Delta$, $S \subseteq E(G)$ strong clique, $H = (V, S)$, $U, C_0 \subseteq V$ disjoint with $|U| = 4$, $p, q, r \in V$ pairwise distinct with $C_0 = \{p, q, r\}$ and $pq, qr, rp \in E(H)$, and every $xy \in E(H)$ with $x, y \notin U$ satisfies $x, y \in C_0$.
   - *Conclusion:*
     $$|S| = |E(H)| \le \max(2\Delta + 10,\; \Delta + 18,\; 25) \le 5\Delta - 10.$$
     *(Subtraction-free branch form: $|U_{\ge 2}| = 2 \implies |S| \le 2\Delta + 10$; $|U_{\ge 2}| = 1 \implies |S| \le \Delta + 18$; $|U_{\ge 2}| = 0 \implies |S| \le 25$; all $\le 5\Delta - 10$ for $\Delta \ge 7$.)*

8. **Theorem B8 (`case_U_eq_4_d10` — Replacement for `PROOF_1A` Theorem 6.3 at $\Delta \ge 10$):**
   - *Hypotheses:* $\Delta \ge 10$, $G$ finite simple $C_6$-free with $\Delta(G) \le \Delta$, $S \subseteq E(G)$ strong clique, $H = (V, S)$, $U \subseteq V$ with $|U| = 4$ and $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 1$.
   - *Conclusion:* $|S| \le 5\Delta - 10$.
   - *Dispatch:* $\sum t_C = 0 \implies |S| \le 4\Delta \le 5\Delta - 10$; $\sum t_C = 1$ invokes Lemma B1: if $H[C_0] \cong K_3$ apply Theorem B7; if $|E(H[C_0])| \le 2$, Lemma 6.1(2) with $|S| + 9 \ge 5\Delta$ and $\Delta \ge 10$ yields $|E(G[U])| + m_{\mathrm{ex}} + e + (2 - |E(H[C_0])|) \le 11 - \Delta \le 1$, so $|E(G[U])| + e \le 1$, and Subcases 4.1A ($\Delta \ge 8$) and 4.1B ($\Delta \ge 10$) of `PROOF_1A` Theorem 6.3 close verbatim via Lemma 6.2 and Lemma 4.1.

#### Part B — $|U| = 5$ Slack Refinement (Surgical Patch to `LD3/CaseU5_Algebra.lean`)

9. **Lemma B9 (`u5_compl_nbr_sum_bound_strong` — P10-A Part (a), Replacement for `PROOF_1A` Lemma 7.4):**
   - *Hypotheses:* $G = (V, E)$ finite simple, $U \subseteq V$ with $|U| = 5$, $e_x : V \to \mathbb{N}$, $m_G \in \mathbb{N}$ with $2m_G = \sum_{x \in U} \bar{d}_x$ and $\sum_{x \in U} e_x + 1 \le m_G$, and $c \in U$. Set $N := \{y \in U : y \neq c \land cy \notin E(G)\}$, $f(x) := |N_G(x) \cap U| + e_x$, and $E_{\mathrm{in}} := E(\overline{G[U]}[N])$ (equivalently $2|E_{\mathrm{in}}| = \mathrm{nonEdgeCount}(G, N, N) := \sum_{x \in N} |\{y \in N : y \neq x \land xy \notin E(G)\}|$).
   - *Conclusion:*
     $$\sum_{x \in N} f(x) + e_c + |E_{\mathrm{in}}| + 1 \le 4|N| + \binom{4 - |N|}{2}$$
     (division-free Lean form: $2\sum_{x \in N} f(x) + 2e_c + \mathrm{nonEdgeCount}(G, N, N) + 2 \le 8|N| + 2\binom{4 - |N|}{2}$).

10. **Lemma B10 (`u5_subcase_B_card_one_d10` & `u5_subcase_B_card_ge_two_d10` — P10-A Part (b)):**
    - *Hypotheses:* Same as Lemma B9, with $B := \{x \in U : \bar{d}_x \ge 2\} \neq \emptyset$ and $c \in B$ satisfying $\forall v \in B,\ e_c \le e_v$.
    - *Conclusion:* There exist distinct $a, b \in N$ with $f(a) \le f(b)$ and
      $$\max(f(c), f(a)) + \max(f(c), f(b)) \le d_c + 7.$$
      *(All branches of `PROOF_1A` Theorem 7.5 already prove $\le d_c + 7$ except `|B| ≥ 2, |N| = 2, f(a) < f(c) ≤ f(b)`, which follows in 2 lines from Lemma B9 by splitting $f(a) \ge 1$ vs. $f(a) = 0 \implies d_a = e_a = 0 \implies a \in B \implies e_c = 0$ and $ab \in E_{\mathrm{in}}$.)*

11. **Theorem B11 (`case_U_eq_5_d10` — Replacement for `PROOF_1A` Theorem 7.5 at $\Delta \ge 10$):**
    - *Hypotheses:* $\Delta \ge 10$, $G$ finite simple $C_6$-free with $\Delta(G) \le \Delta$, $S \subseteq E(G)$ strong clique, $H = (V, S)$, $U \subseteq V$ with $|U| = 5$ and $\sum_{C \in \mathrm{comp}(H - U)} t_C = 0$.
    - *Conclusion:* $|S| \le 5\Delta - 10$.
    - *Dispatch:* If $B = \emptyset$, Lemma 7.2 ($\Delta \ge 6$); if $B \neq \emptyset$, Lemma B10 gives $M_a + M_b \le d_c + 7$, whence $M_a + M_b + 3 \le d_c + 10 \le d_c + \Delta$, triggering Lemma 7.3 ($\Delta \ge 7$) and Lemma 4.2 (`P3_weak_C6`).

#### Part C — Final Target Theorem (`LD3/Main.lean`)

12. **Theorem 1B (`c6free_strongClique_le_d10`, plus `_maxDegree` and `_fin` corollaries):**
    - *Hypotheses:* Integer $\Delta \ge 10$, finite simple $C_6$-free graph $G = (V, E)$ with $\Delta(G) \le \Delta$, strong clique $S \subseteq E(G)$.
    - *Conclusion:* $|S| \le 5\Delta - 10$ (equivalently $\omega'_2(G) \le 5\Delta(G) - 10$ whenever $\Delta(G) \ge 10$).
    - *Assembly:* Lemma 2.1 ($\mu(H) \le 5$) + Corollary 3.4 (Tutte–Berge) $\to$ Theorem 5.5 ($|U| \le 3$, $\Delta \ge 10$), Theorem B8 ($|U| = 4$, $\Delta \ge 10$), Theorem B11 ($|U| = 5$, $\Delta \ge 10$).

---

### Final Assessment

Mathematically, **both `P10-A` and `P10-B` are 100% sound**, independently verified line-by-line and by exhaustive finite/SAT checks (`/tmp/pdrev/verify_p10a.py`, `/tmp/pdrev/verify_p10b.py`), and together with `PROOF_1A` §§1–5 they cover **every single** $\Delta \ge 11$ barrier in `PROOF_1A.md`. The only required fixes before writing `PROOF_1B_D10.md` and formalizing Tier 1 in Lean are specification-level cleanups on `P10-B`: explicitly include the required hypothesis $E(H - U) = E(H[C_0])$ (exposing it from `exists_unique_comp_of_compHalfSum_one`), use the ambient complement $I_0 = V \setminus (U \cup C_0)$ (Finding F7), avoid double-counting $E(H[W])$ in the edge count, and place `P10-B` in its own module (`CaseU4_K3.lean`) to keep every Lean module near or below the `~250 MB` Lean-only gate. (Downstream, before formalizing Tiers 2–3, fix the two bugs found in Section (3): `P8-A`'s bipartite `T2m` formula at $d - s = 0$ and `P9-C`'s center-selection rule.)

Verdict: TIER1-OK-WITH-FIXES
