# VERIFY-318: bounded-range poset balance, shared middle-anchor budget

PR #318, "Strengthen the bounded-range poset balance margin". Branch: `brian/poset-shared-middle-budget-20261207`. Report: `research/reports/2026-12-07-poset-shared-middle-budget/`.

## Verdict history

| Date | Lane | Head examined | Verdict |
|---|---|---|---|
| 2026-12-09 | `math-verify-318` | `3c244ca7e` | **FAIL headline bar.** The lane brief of `math-formalize-318` summarizes the result as: "3 Lean files hold numerical ingredients only, no poset margin statement; builds/axioms/PDF passed." That lane's own report was never committed: no `VERIFY-318.md` existed on any ref on 2026-12-10. So this one-line summary is the only record of it, and it is kept here unchanged. |
| 2026-12-10 | `math-formalize-318` | `3aa0c35ea`; the Lean sources are final as of `45714a532` | **PARTIAL.** The definitions and the headline statement are in Lean. All four new ingredients of the PR are kernel-checked: the shared middle-anchor budget, the marked-path bound, the first-vertex bound and the margin arithmetic. So is the reduction `ACPPParametric → Headline`. The headline itself is **not** proved: it rests on `ACPPParametric`, the unformalized argument of Aires–Chan–Pak–Panova v2, §§2–4, stated in Lean as an explicit hypothesis (§I.13). Report: Part I. |
| 2026-12-10 | `math-formalize2-318` | `bf755a81c` (Lean sources final; the report commit follows) | **PARTIAL.** Master is merged in (`7f1aef190`) and CI is green. The argument of ACPP v2, §§2–4 is now formalized: `ACPPParametric` is proved from four explicit statements, `CitedInputs` (Lemma 2.1, [BFT95, Thms 4.1, 4.2], and the Case D inequalities (2.1)–(2.2), all cited by ACPP without proof) and `ACPPLemma23` (ACPP's Lemma 2.3, proved in its Appendix A). This hypothesis is strictly smaller than `ACPPParametric`, and `Headline` is proved from it (`headline_of_cited`). `Headline` itself is still **not** proved. Report: Part II. |

The 2026-12-09 FAIL concerned the state before this lane: three standalone files of scalar binomial lemmas, and no poset statement. Part I supersedes it where they differ. The PR's dated evidence ledger (`README.md`, `VERIFICATION.md`, pinned in `SHA256SUMS`) is left byte for byte. Its line "no new Lean certificate" describes 2026-12-07.

Part II supersedes Part I where they differ. In particular, the remaining gap of §I.13 is now the smaller one of §II.11, and §II.2 replaces the reading notes of §I.1.

# Part I: formalization lane `math-formalize-318` (nibbles), 2026-12-10

- **Brief.** Formalize the headline in Lean, in this priority order:
  1. faithful definitions and the headline statement exactly as the PR claims it;
  2. Lean-checked components: the shared middle-anchor budget, the margin derivation from the merged directional bound (#122), and the marked-path extension;
  3. exact finite regressions as kernel-checked certificates, where feasible.

  Import the new modules into the default build target. If the full headline is infeasible, do the largest faithful increment, name the exact remaining gap, and report PARTIAL.
- **Start.** PR #318 at head `3c244ca7e9c34b3a249ff00818b144166966a4fd`, fetched and confirmed (draft, open, base `master`). Worktree `worktrees/math-formalize-318`, detached at that commit.
- **Lane commits.**
  - `212e94b78`: the Lean development and its import, and the move of #122's file.
  - `7f5625702`: this report, `lean/docs/poset-shared-middle-budget.md`, the preprint and the `CONTENTS.md` entry.
  - `45714a532` tidies `Chain.lean` and `Imposed.lean` without changing any statement or proof step:
    - `variable [Fintype α] in` replaces an `omit`/`variable` pair;
    - one docstring cited a nonexistent lemma name;
    - one docstring's indexing now matches the statement.

    The audit and replay numbers below are for these final sources.
  - `3aa0c35ea` rewords one sentence of the paper's abstract so that the margin reads as conditional from the start, and rebuilds the PDF (§I.12). It makes no Lean change.
  - A last commit records the CI runs (§I.8). It also states the sources exactly, here and in `lean/docs/poset-shared-middle-budget.md`: how the replay enumerates posets, and which parts of ACPP v2 were read verbatim. It changes no Lean source and not the paper.
- **Toolchain.** `lean/lean-toolchain` is `leanprover/lean4:v4.35.0`; the binary reports `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. Mathlib is at `56a005855ea17e0b0958f73ec801ae140b0a1679`, per `lean/lake-manifest.json`. Nothing was installed and no pin was changed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.40 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`, `lean/MathProofs/PosetSharedMiddle/`):

| Statement (`Statement.lean`) | Content | Proof |
|---|---|---|
| `SharedMiddleBound` | `P[a ≺ b ≺ c] ≥ 1/F(D)` for every feasible three-mark order in a finite poset of range at most `D` (the PR's Theorem A) | `sharedMiddleBound` |
| `MarkedPathBound` | a feasible event determined by the relative order of `S` has probability `≥ ∏_{x∈S} H(π(x))^{-1/2}`, with `H(d) = C(2d, d)` | `markedPathBound` |
| `FirstVertexBound` | a vertex of least expected height that is incomparable with some element has `d₁ ≥ 1/(D+1)` | `firstVertexBound` |
| `MarginArithmetic` | for `D ≥ 4` and `η = 1/(12F(D))`: `c₀ + η < 67/242`, `(5+3√5)η < 1/F(D)`, and `η < M/6` whenever `M ≥ 1/(D+1)` | `marginArithmetic` |
| `ACPPParametric → Headline` | the headline, from the four rows above and the parametric form of ACPP v2 | `headline_of_acppParametric` |

`components` bundles the first four rows. Every theorem listed in §I.4 depends only on `propext`, `Classical.choice` and `Quot.sound`; `F_four` depends on no axioms. The development contains no `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by` or `extern` (§I.5).

**Not proved:** `Headline`, i.e. `δ(P) > (5−√5)/10 + 1/(12F(D))` for every finite non-chain poset of range at most `D ≥ 4`. The exact gap is `ACPPParametric` (§I.13).

## I.1 Statement fidelity

### Definitions (`Statement.lean`, plain Mathlib)

- `LinExt α := {r : α ≃ Fin (Fintype.card α) // StrictMono r}`. This is definitionally `PosetFiber.RankLinearExtension α` of #122 (`Extension.lean`: `linExt_eq_rankLinearExtension : … := rfl`).
- `L.Before x y := L.1 x < L.1 y`.
- `prob E := #{L // E L} / #LinExt` (as reals): the uniform distribution on linear extensions.
- `Incomp x y := ¬ x ≤ y ∧ ¬ y ≤ x`; `incompDeg x := Nat.card {y // Incomp x y}`, which is `π(x)`. `IsThin α D := ∀ x, incompDeg x ≤ D` is the PR's "incomparability degree at most D", ACPP's `π(P) ≤ D`, and "D-thin".
- `balance α := ⨆ p : {p : α × α // p.1 ≠ p.2}, min (P[p.1 ≺ p.2]) (P[p.2 ≺ p.1])`, which is `δ(P)`.
- `expBefore v := ∑_w P[w ≺ v]`. This equals `h(v) − 1` for ACPP's expected height `h` (§4.1), so `d₁ = expBefore v₁`.
- `f D s := C(D+s, s)`, `F D := f D (D/2) * f D (D − D/2)` (`⌊D/2⌋` and `⌈D/2⌉`), `H d := C(2d, d)`, `c0 := (5 − √5)/10`.
- `DependsOn S E`: two extensions that order every pair of `S` the same way agree on `E`.

`Balance.lean` checks that the definitions behave as intended:

- `prob_add_prob_not`: `P[E] + P[¬E] = 1`;
- `prob_before_add`: `P[x≺y] + P[y≺x] = 1` for `x ≠ y`;
- `exists_before` and `prob_before_pos`: both orders of an incomparable pair are feasible and have positive probability;
- `le_balance`, `balance_le_half` and `balance_pos`: `min(P[x≺y], P[y≺x]) ≤ δ(P) ≤ 1/2`, and `δ(P) > 0` for a non-chain;
- `headline_bound_lt_half` (in `Main.lean`): the bound claimed by the headline is below `1/2`, so `balance_le_half` does not already refute `Headline`.

### Claims of the PR versus Lean

Quotes are from `research/reports/2026-12-07-poset-shared-middle-budget/README.md` (R) and `marked-path/README.md` (M).

| Claim (quote) | Lean | Status |
|---|---|---|
| R: "Fix a finite poset P of incomparability degree at most D and any feasible three-mark order a<b<c … Then Pr(a<b<c) >= 1/F(D)." | `SharedMiddleBound`, `shared_middle` | proved |
| R: "Both blocks are subsets of I_P(b). They are disjoint … Hence s+t≤D" | `chain_count` (budget `n₁ + o₁ ≤ π(b)`), `Imposed.incompDeg_up_b_add_le` | proved |
| R: "The ratio f(k+1)/f(k)=1+D/(k+1) decreases with k, so exchange … This gives F(D)." | `f_exchange`, `f_mul_le_G`, `G_monotone`, `f_mul_le_F` | proved |
| R: "one can therefore use max over s+t≤D of binom(D−1+s,s)binom(D+t,t), but F(D) will suffice below" | — | not formalized (not used) |
| M: "If a relative-order event on S is feasible, its probability is at least prod_i H(d_i)^(-1/2). In particular for D-thin P the lower bound is H(D)^(-m/2)." | `MarkedPathBound`, `marked_path`, `marked_path_thin` (as `P[E]² ≥ H(D)^{-m}`) | proved |
| M: "For D>=1 and **even** m this uniform bound is sharp" | — | not formalized |
| M: "This improves the generic positive marked-event estimate in [ACPP v2, Lemma 3.1]" | `marked_path_ge_acpp`: the bound implies `P[E] ≥ (D+1)^{-m(D+1)}` | proved |
| R: "the first expected-height vertex v₁ is minimal … There is another minimal z … Thus Pr(z<v₁)≥1/(D+1), so M≥d₁≥1/(D+1)" | `minimal_of_expBefore_le`, `minimal_pair`, `first_vertex`, `FirstVertexBound` | proved; the hypothesis "in a nontrivial connected component" is replaced by "`v` is incomparable with some element" (§I.1 note) |
| R: "Since F(D)≥F(4)=225, c0+η<2764/10000+1/2700<67/242" | `F_four`, `F_ge_225`, `margin_case_C` | proved |
| R: "Their corrections R are bounded by (5+3√5)η<q3" | `margin_correction` | proved (arithmetic part) |
| R: "Lemma 4.2 gives delta≥c0+M/6>c0+η" | `margin_first_vertex` (`η < M/6`) | proved (arithmetic part) |
| R: "Thus for D≥4, delta(P)>c0+1/[12 F(D)]." | `Headline` | **stated, not proved**; `headline_of_acppParametric` proves it from `ACPPParametric` |
| R: "Stirling gives F(D)=Theta((27/4)^D/D), versus the published denominator 12(D+1)^(3(D+1))" | `F_le_eight_pow`, `F_lt_acpp`, `acpp_margin_lt` | the comparison is proved; the asymptotic is not formalized |
| R: "Distinct incomparability components are ordinally arranged, so choosing any nontrivial component gives the result for P." | part of `ACPPParametric` | not formalized |
| R: "For D≤6 the stronger known 1/3 bound follows from range ≤6 (cited by ACPP)." | — | cited only |

*Note on `FirstVertexBound`.* In a connected incomparability graph with at least two vertices, every vertex is incomparable with some element, so the Lean hypothesis is what §4.3 uses. Lean proves the bound for every finite poset, connected or not.

### ACPP v2 references

arXiv:2609.30888v2, "Breaking the Infinite Barrier in the 1/3–2/3 Conjecture" (M. Aires, S. H. Chan, I. Pak, G. Panova), revised 2026-10-28. These were read verbatim on 2026-12-10:

- Theorem 1.3: "For an integer D≥2, let P=(X,<) be a finite poset that is not a chain, such that π(P)≤D. Then: δ(P) > (5−√5)/10 + η_D where η_D := (D+1)^{−3(D+1)}/12."
- Lemma 2.3, which gives `67/242` for Case C.
- Lemma 2.4, eq. (2.5).

The following were read only through a model-extracted summary of the HTML page, not verbatim: Lemma 3.1 (`q_m = (D+1)^{-m(D+1)}`), Lemma 3.2(iii) and its two events, the correction bound (3.7), Lemmas 4.1–4.2, and the bound `d₁ ≥ q₂` of §4.3. That summary agrees with the PR's own description in R. These items are used only to describe `ACPPParametric`, in its docstring and in the paper's §10. No Lean statement depends on them.

## I.2 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. In brief:

- `PosetPairShuffle` is #122, moved byte-identical (SHA-256 `00b4895d…53ed`).
- `Extension` restates #122 as `card_le_before_mul_choose`.
- `Imposed` adds one comparison `a ≺ b` and closes it transitively: `z ≤_Q w ↔ z ≤ w ∨ (z ≤ a ∧ b ≤ w)`. Its linear extensions are exactly those of `α` with `a` before `b` (`card_imposed_eq`), and it creates no incomparability.
- `Chain` (`chain_count`) imposes a feasible chain of anchors from left to right and applies #122 at each step, charging the step's two groups to its two anchors, with `nᵢ + oᵢ ≤ π(aᵢ)`.
- `SharedMiddle` is the chain bound for `[a, b, c]` plus the exchange lemma.
- `MarkedPath` sorts `S` by a feasible extension, applies the chain bound, and uses `C(s+t, s)² ≤ H(s)H(t)` (Vandermonde and Cauchy–Schwarz) and `H(s)H(t) ≤ H(s+t)`.
- `FirstVertex` uses #122 with a singleton group.
- `Margin` is real arithmetic.
- `Main` holds the reduction.

#122 was not in the library on any branch; it lived only in `research/dossiers/poset-pair-shuffle/`. To import it without keeping two copies, the file was moved with `git mv`, unchanged, and the dossier README says where it went and gives its SHA-256. On `master`, `VERIFY-331.md` and `VERIFY-340.md` cite the old path with the same SHA-256, so the move breaks no recorded hash.

## I.3 Fresh build (repository pin, empty output directory)

Each module was compiled one at a time, in dependency order, into an empty directory, with warnings as errors. The command, run from `lean/`:

```
LEAN_PATH=<toolchain lib>:<pinned Mathlib and dependency oleans>:$FRESH \
  lean -DwarningAsError=true -R . -o $FRESH/<M>.olean -i $FRESH/<M>.ilean <M>.lean
```

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `MathProofs/PosetPairShuffle` | 0 | 13.63 s | 3.39 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Statement` | 0 | 0.92 s | 2.13 GB | `95ef323ddb1c4031` |
| `PosetSharedMiddle/Extension` | 0 | 1.18 s | 3.39 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.28 s | 3.38 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.68 s | 3.40 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.23 s | 2.23 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.21 s | 3.37 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.30 s | 3.40 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.16 s | 3.38 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.96 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.18 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/Main` | 0 | 1.15 s | 3.37 GB | `63af53fd38f96032` |

No module printed any message. The first run took 13.6 s instead of about 1 s because the cache was cold on a shared machine. The sources at `212e94b78` gave the same result: every module exited 0, with the same RSS range. The aggregate root `lean/Mathproofs.lean` changed by one import line (§I.9). It was not rebuilt locally, because that would rebuild the whole library; CI builds it (§I.8).

## I.4 Axiom audit

The driver `Audit318.lean` (Appendix A, SHA-256 `ffd414d6…c9fc`) imports `MathProofs.PosetSharedMiddle.Main`. Output, exit 0:

```
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_acppParametric' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sharedMiddleBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.markedPathBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.firstVertexBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marginArithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.shared_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.shared_middle_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.chain_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marked_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marked_path_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marked_path_ge_acpp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.first_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minimal_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.f_mul_le_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.choose_sq_le_H' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.H_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.F_four' does not depend on any axioms
'PosetSharedMiddle.F_ge_225' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.F_lt_acpp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acpp_margin_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_bound_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.balance_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.balance_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_before_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetFiber.choose_bound_for_rank_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
PosetSharedMiddle.headline_of_acppParametric : PosetSharedMiddle.ACPPParametric → PosetSharedMiddle.Headline
PosetSharedMiddle.components : PosetSharedMiddle.SharedMiddleBound ∧
  PosetSharedMiddle.MarkedPathBound ∧ PosetSharedMiddle.FirstVertexBound ∧ PosetSharedMiddle.MarginArithmetic
```

The driver also prints `Headline` and `ACPPParametric` with `#print`. Their elaborated forms match `Statement.lean`.

## I.5 Source scan (forbidden constructs)

```
grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\baxiom\s|implemented_by|@\[extern|\bunsafe\b|\bopaque\b|csimp|ofReduceBool|skipKernelTC|decide\s*:=\s*true|Classical\.ofNonempty|debug\." \
  lean/MathProofs/PosetSharedMiddle/*.lean lean/MathProofs/PosetPairShuffle.lean
```

No matches (grep exit 1). Finite facts use `decide` (`F_four`), `omega` or `norm_num`.

## I.6 Independent kernel replay (`leanchecker`)

```
PATH=$TC/bin:$PATH LEAN_PATH=<toolchain lib>:<dependency oleans>:$FRESH \
  systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 600 leanchecker <Module>
```

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetPairShuffle` | 0 | 1.81 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 0.97 s | 1.83 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.23 s | 2.96 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.24 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.25 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.11 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.23 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.22 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.21 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.00 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.21 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.22 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` (control) | 1 | 0.52 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## I.7 Negative controls

`Neg318.lean` (Appendix B) imports the development and checks that the audit can detect the forbidden constructs. Output, exit 0:

```
Neg318.lean:3:8: warning: declaration uses `sorry`
'neg_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'neg_native' depends on axioms: [neg_native._native.native_decide.ax_1_1]
'neg_headline' depends on axioms: [neg_axiom, propext, Classical.choice, Quot.sound]
```

So `sorry`, `native_decide` and a postulated `ACPPParametric` each show up in `#print axioms`, while the theorems of §I.4 show only the standard three.

## I.8 Continuous integration

`.github/workflows/lean_action_ci.yml` runs `leanprover/lean-action@v1` in `lean/`. That runs `lake build`, which builds the default target `mathproofs` (`Main` → `Mathproofs` → `MathProofs.PosetSharedMiddle.Main`). Every lane commit passed, on both the push and the pull_request event:

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `212e94b78` | push | [48536951969](https://github.com/derekblair/math-proofs/actions/runs/48536951969) | success | 11:35:39 → 11:48:44 |
| `212e94b78` | pull_request | [48536961033](https://github.com/derekblair/math-proofs/actions/runs/48536961033) | success | 11:35:42 → 11:58:06 |
| `7f5625702` | push | [48538913031](https://github.com/derekblair/math-proofs/actions/runs/48538913031) | success | 11:47:21 → 12:04:43 |
| `7f5625702` | pull_request | [48538920461](https://github.com/derekblair/math-proofs/actions/runs/48538920461) | success | 11:47:24 → 12:10:17 |
| `45714a532` | push | [48539333574](https://github.com/derekblair/math-proofs/actions/runs/48539333574) | success | 11:49:55 → 11:52:18 |
| `45714a532` | pull_request | [48539338887](https://github.com/derekblair/math-proofs/actions/runs/48539338887) | success | 11:49:57 → 12:03:29 |
| `3aa0c35ea` | push | [48539487222](https://github.com/derekblair/math-proofs/actions/runs/48539487222) | success | 11:50:48 → 11:53:10 |
| `3aa0c35ea` | pull_request | [48539494513](https://github.com/derekblair/math-proofs/actions/runs/48539494513) | success | 11:50:50 → 12:04:56 |

The logs of runs 48536951969 (first lane commit) and 48539494513 (last commit with a Lean or paper change) were downloaded with `gh run view <id> --log` and checked:

- Each built all twelve modules: `Built MathProofs.PosetPairShuffle` and `Built MathProofs.PosetSharedMiddle.<M>` for each of the eleven `<M>`.
- Each ended with `Build completed successfully (18362 jobs)`.
- Neither contains `declaration uses 'sorry'`.
- The only messages on these files are two kinds:
  - Lake's notice that an import "is designed for use with the module system". Lake prints it for 50 files in the repository, including files this lane does not touch, such as `Mathproofs/JacobiStirling/Basic.lean`.
  - The two `#print axioms` lines that #122 already contains (`PosetPairShuffle.lean:474–475`), each giving `[propext, Classical.choice, Quot.sound]`.

The run times vary because the runners were shared. Runs whose cache was warm finish in about 2.5 minutes.

The commit that adds this table changes only two Markdown files: this file and `lean/docs/poset-shared-middle-budget.md`. Its own CI runs are therefore not listed here.

## I.9 Import placement and merge check

`lean/Mathproofs.lean` gains one line, `import MathProofs.PosetSharedMiddle.Main`, before `import MathProofs.SeamB.C049_A372556`. `master` changes this file only at its end, so the line is placed away from that change. `git merge-tree --write-tree origin/master 212e94b78` exits 0 with tree `306b1646…` (no conflicts).

## I.10 The PR's standalone scalar Lean files

`marked-path/AntichainTriple.lean`, `ComparableTriple.lean` and `MarkedPathTransfer.lean` are unchanged and not in the default target. They are the "numerical ingredients" of the 2026-12-09 verdict. Each still compiles standalone with `-DwarningAsError=true` (exit 0), and none is used by the new development.

## I.11 Finite regressions

`replay.py` (log: "5228 posets; 309334 feasible oriented triples (157830 both conditional steps nontrivial); 5,151 split inequalities; Case C and correction constants passed") checks instances of theorems that Lean proves for all inputs:

| Replay assertion (`replay.py`) | General Lean theorem |
|---|---|
| l. 53, `F*v>=len(le)`. It is checked for every feasible ordered triple of each of the 5228 posets on `{0,…,n−1}`, `n = 3..6`, whose order extends the natural order (naturally labelled posets: every isomorphism type occurs). Here `F = F(D)` for that poset's range `D`. | `shared_middle_count`: `#ext ≤ #{a≺b≺c} · F(D)` for every finite poset of range `≤ D` |
| l. 57, `not A&B and len(A\|B)<=D` (the two blocks charged to the middle element) | the budget `n₁ + o₁ ≤ π(b)` in `chain_count` |
| l. 62, `comb(d+s,s)*comb(d+d-s,d-s)<=comb(d+k,k)*comb(d+ell,ell)` for `d ≤ 100`, `s ≤ d` (the 5,151 split inequalities) | `f_mul_le_F`: `f(D,s) f(D,t) ≤ F(D)` whenever `s + t ≤ D`, for every `D` |
| ll. 64–65, `Q(559,250)**2<5`, `Q(2764,10000)+Q(1,2700)<Q(67,242)`, `5+3*Q(9,4)<12`, `Q(9,4)**2>5` | `margin_case_C` and `margin_correction`. Their √5 bounds are `sqrt_five_gt` (`2236/1000 < √5`, the replay's `559/250`) and `sqrt_five_lt` (`√5 < 7/3`, in place of the replay's `9/4`). |

A separate kernel certificate for the finite instances would add nothing, so none was written (brief item 3, "where feasible": subsumed).

## I.12 Paper

- **Location.** `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf` (new; this mirrors `preprints/<slug>/`).
- **What it claims.** It proves the four components and states Lean's role for each. It calls the margin **conditional** throughout: in the abstract, in §1 "What Lean proves", in Definition 10.1 and Theorem 10.2, and in §12 "What is not claimed". It lists the PR claims that are not formalized: sharpness of the marked-path bound, the `a ∥ c` refinement, and the Stirling asymptotic.
- **Build.** Tectonic 0.17.0, offline cache only (no install or download), run in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0. The TeX log has no warnings: no overfull or underfull boxes and no undefined references. Building again in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `297bd1c0805f429d7adc3879c79c7621841b60a6efd4b527f3115e727d665fdb`
  - `paper.pdf` SHA-256: `7b974ecfb6e02105b6685e8d8041e3dfc1803ebe1d0d67038a33fbf74c668339`
  - 8 pages, US letter.
- **Visual check.** All 8 pages were rendered with `pdftoppm -r 70` and inspected: title page and abstract, results list, proofs, the Lean table on page 7, references. Earlier drafts had an overfull line and a loosely set bibliography entry; both were fixed before the final build. The final abstract was rendered and checked again after its rewording.

## I.13 The exact remaining gap, and what would close it

`ACPPParametric` (in `Statement.lean`) takes `D ≥ 2` and reals `q, m, η`. Its hypotheses:

- every feasible `a ≺ b ≺ c` in every finite poset of range `≤ D` has probability `≥ q`;
- every vertex of least expected height that is incomparable with some element has `d₁ ≥ m`;
- `η > 0`, `c₀ + η < 67/242`, `(5+3√5)η < q` and `η < m/6`.

Its conclusion: every finite non-chain poset of range `≤ D` has `δ(P) > c₀ + η`.

It packages exactly the parts of ACPP v2 that are not formalized:

- Lemmas 2.1, 2.3 and 2.4: the Brightwell–Felsner–Trotter case analysis, including Appendix A's `67/242`;
- Lemma 3.2, with `q₃` replaced by `q` in (iii);
- Lemmas 4.1 and 4.2;
- §4.3, with `d₁ ≥ q₂` replaced by `d₁ ≥ m`;
- the reduction to a connected incomparability graph.

PR #318 reads ACPP v2 as proving this. That reading was checked by hand against the parts of ACPP v2 read verbatim (§I.1). Lean does not assert it.

Closing the gap means formalizing that argument, mainly the BFT case analysis. That is a much larger project than this lane, and it was not attempted.

## I.14 Files changed by this lane

- `lean/MathProofs/PosetPairShuffle.lean`, moved unchanged from `research/dossiers/poset-pair-shuffle/`; the dossier `README.md` notes the move.
- `lean/MathProofs/PosetSharedMiddle/` (new): `Statement`, `Extension`, `Imposed`, `Chain`, `Binomial`, `SharedMiddle`, `MarkedPath`, `FirstVertex`, `Margin`, `Balance`, `Main`.
- `lean/Mathproofs.lean`: one import line.
- `lean/docs/poset-shared-middle-budget.md` (new).
- `preprints/poset-shared-middle-budget/paper.tex`, `paper.pdf` (new).
- `CONTENTS.md`: one entry under "Additional preprints".
- `VERIFY-318.md` (this file).

## Appendix A: `Audit318.lean` (SHA-256 `ffd414d6fe0174ab8e3e99caf5fcf5d5ac6c04492c24d8c53d165f727bb3c9fc`)

```lean
import MathProofs.PosetSharedMiddle.Main

#print axioms PosetSharedMiddle.components
#print axioms PosetSharedMiddle.headline_of_acppParametric
#print axioms PosetSharedMiddle.sharedMiddleBound
#print axioms PosetSharedMiddle.markedPathBound
#print axioms PosetSharedMiddle.firstVertexBound
#print axioms PosetSharedMiddle.marginArithmetic
#print axioms PosetSharedMiddle.shared_middle
#print axioms PosetSharedMiddle.shared_middle_count
#print axioms PosetSharedMiddle.chain_count
#print axioms PosetSharedMiddle.marked_path
#print axioms PosetSharedMiddle.marked_path_thin
#print axioms PosetSharedMiddle.marked_path_ge_acpp
#print axioms PosetSharedMiddle.first_vertex
#print axioms PosetSharedMiddle.minimal_pair
#print axioms PosetSharedMiddle.f_mul_le_F
#print axioms PosetSharedMiddle.choose_sq_le_H
#print axioms PosetSharedMiddle.H_mul_le
#print axioms PosetSharedMiddle.F_four
#print axioms PosetSharedMiddle.F_ge_225
#print axioms PosetSharedMiddle.F_lt_acpp
#print axioms PosetSharedMiddle.acpp_margin_lt
#print axioms PosetSharedMiddle.headline_bound_lt_half
#print axioms PosetSharedMiddle.balance_le_half
#print axioms PosetSharedMiddle.balance_pos
#print axioms PosetSharedMiddle.prob_before_add
#print axioms PosetFiber.choose_bound_for_rank_extensions
#check @PosetSharedMiddle.headline_of_acppParametric
#check @PosetSharedMiddle.components
#print PosetSharedMiddle.Headline
#print PosetSharedMiddle.ACPPParametric
```

## Appendix B: `Neg318.lean` (SHA-256 `91bf720e58b24fad54c8d104ac239c5751910d47a066c73de87cd635d7a8c667`)

```lean
import MathProofs.PosetSharedMiddle.Main

theorem neg_sorry : PosetSharedMiddle.Headline := by sorry
#print axioms neg_sorry
theorem neg_native : PosetSharedMiddle.F 4 = 225 := by native_decide
#print axioms neg_native
axiom neg_axiom : PosetSharedMiddle.ACPPParametric
theorem neg_headline : PosetSharedMiddle.Headline :=
  PosetSharedMiddle.headline_of_acppParametric neg_axiom
#print axioms neg_headline
```

# Part II: formalization lane `math-formalize2-318` (nibbles), 2026-12-10

- **Brief.** Tranche 2, after Part I's PARTIAL verdict. In order:
  1. merge current `master` into the branch, resolving conflicts by union, push, and confirm CI green and mergeable, with no statement weakened;
  2. formalize `ACPPParametric` incrementally, largest faithful increment first: the reduction to a connected incomparability graph, then ACPP Lemmas 2.1, 2.3 and 2.4 (the Brightwell–Felsner–Trotter case analysis, including Appendix A's `67/242`), Lemma 3.2, Lemmas 4.1 and 4.2, and §4.3, reading ACPP v2 verbatim for every part formalized and stating each lemma exactly as ACPP states it;
  3. if the whole of `ACPPParametric` is out of reach, deliver the largest proved increment, restate the remaining gap as a strictly smaller explicit hypothesis, and report PARTIAL, without weakening `Headline` or `ACPPParametric`.
- **Start.** PR #318 at `d61a5117c45099f8afbbe5881018d35a9b7e7705`, draft, open, and DIRTY against `master` (`197cc5db3`, after #291 and #301 merged). Same worktree, detached HEAD; pushes are fast-forward.
- **Lane commits.**
  - `7f1aef190`: merge of `origin/master` (§II.1).
  - `d26e51fc3`: `ACPP/Expect`, `Defs`, `Swap`, `Component`, `CaseD`, `Dual`, `Structure`, `ChooseTriple`; the connected reduction, Corollary 2.2, Lemmas 2.4, 3.1, 3.2 and 4.1.
  - `4a469de1e`: `ACPP/Displacement`, `ACPP/Theorem13`; Lemma 4.2, §4.3, Theorem 1.3, `ACPPParametric` and `Headline` from the inputs.
  - `bf755a81c`: Lemma 2.3 becomes a hypothesis of its own, separate from `CitedInputs`. ACPP v2 proves it (Appendix A), so it does not belong among the results ACPP cites without proof. Two docstrings now name the right lemma (`bftR_nonneg`). The Lean sources are final as of this commit.
  - A last commit adds this Part II, updates `lean/docs/poset-shared-middle-budget.md`, and rebuilds the paper (§II.10). It makes no Lean change.
- **Toolchain.** Unchanged from Part I: Lean 4.35.0, Mathlib `56a005855ea1`; `master` changed neither. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.63 GB. Free disk stayed above 500 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`, new directory `lean/MathProofs/PosetSharedMiddle/ACPP/`), with only the standard axioms:

| ACPP v2 | Lean statement (`ACPP/Defs.lean`) | Proof | Hypotheses |
|---|---|---|---|
| §4, reduction to a connected `G(P)` | `ACPPParametricConnected → ACPPParametric` | `acppParametric_of_connected` | none |
| Corollary 2.2 | `ACPPCorollary22` | `acppCorollary22` | Lemma 2.1 |
| Lemma 2.4, (2.5) and (2.6) | `ACPPLemma24` | `acppLemma24` | Lemma 2.1; the Case D inequalities |
| (2.1), first inequality `2a₁ + a₂ ≤ S` | `0 ≤ bftR x y z` | `bftR_nonneg` | none |
| Lemma 3.1 | `ACPPLemma31` | `acppLemma31` | none |
| Lemma 3.2 (i)–(v) | `ACPPLemma32` | `acppLemma32`; parametric form `bft_structure` | `CitedInputs`, Lemma 2.3 |
| Lemma 4.1 | `ACPPLemma41` | `acppLemma41` | none |
| Lemma 4.2, with Claims 4.3 and 4.4 | `ACPPLemma42` | `acppLemma42`; parametric form `lemma42_param` | `CitedInputs`, Lemma 2.3 |
| Theorem 1.3 | `ACPPTheorem13` | `acppTheorem13` | `CitedInputs`, Lemma 2.3 |
| §§2–4, parametric (`Statement.lean`) | `ACPPParametric` | `acppParametric_of_cited` | `CitedInputs`, Lemma 2.3 |
| PR #318's headline (`Statement.lean`) | `Headline` | `headline_of_cited` | `CitedInputs`, Lemma 2.3 |

`Headline` and `ACPPParametric` are unchanged from Part I. `Headline` is **not** proved: it rests on `CitedInputs` and `ACPPLemma23` (§II.11).

## II.1 Merging `master`

`git merge origin/master` at `197cc5db3` gave one conflict, in `CONTENTS.md` under "Additional preprints". It was resolved by union: master's #301 entry and this PR's #318 entry are both kept, in PR order. `lean/Mathproofs.lean` merged cleanly, so master's import list is intact and this PR still adds exactly one line, `import MathProofs.PosetSharedMiddle.Main`. No module on `master` uses the `PosetFiber` or `PosetSharedMiddle` namespaces. The merge commit `7f1aef190` was pushed. Its CI passed (§II.9), and GitHub then reported the PR as MERGEABLE and CLEAN. At the end of the lane `master` is still `197cc5db3`; `git merge-tree --write-tree origin/master HEAD` exits 0.

## II.2 Reading ACPP v2

The arXiv PDF of arXiv:2609.30888v2 (SHA-256 `0ef795dad5b3f1835118c735549991d679db9437fd8bca0488416aea70890332`) was converted with `pdftotext -layout`. Sections 2, 3 and 4 and Appendix A were read verbatim from that text. This replaces the note in §I.1 that Lemmas 3.1, 3.2(iii), 4.1 and 4.2 and the bound `d₁ ≥ q₂` had been read only through a summary. The reading agrees with how Part I described them.

Each docstring in `ACPP/Defs.lean` quotes the ACPP sentence it transcribes. The choices the transcription makes:

- **Positions.** ACPP numbers positions from 1. `L.1 x : Fin n` numbers them from 0, so `f(x) = L.1 x + 1`, and `height x = E[L.1 x] + 1` is ACPP's `h(x)`. Enumerations `v : Fin n ≃ α` are numbered from 0, so `v ⟨i, _⟩` is ACPP's `v_{i+1}`.
- **BFT triples and Cases A–D** are transcribed literally. ACPP treats each case "up to the dual" (reversing the order and the triple). Lean proves the dual cases by applying the same statements to the dual poset (`ACPP/Dual.lean`).
- **Lemma 3.2 (iv)** ("`xy` and `yz` are bridges of `G(P)`") is transcribed with Mathlib's `SimpleGraph.IsBridge` on the incomparability graph `incompGraph`.
- **Lemma 4.1** quantifies over every enumeration in nondecreasing order of height ("breaking ties arbitrarily"), and **Lemma 4.2** over every `k` that Lemma 4.1 could return.
- **Parametric forms.** `bft_structure` and `lemma42_param` prove Lemmas 3.2 and 4.2 with `q₃`, `η_D` replaced by any `q`, `η` such that `q` bounds every feasible three-element chain event, `c₀ + η < 67/242` and `(5 + 3√5)η < q`. These are the only properties of `q₃` and `η_D` that ACPP's proofs use. The exact lemmas follow from Lemma 3.1 and (3.1).
- **The Case D inequalities.** ACPP (2.1)–(2.2) quotes four inequalities from [BFT95]. Lean proves the first, `2a₁ + a₂ ≤ S`, from the exchange identities `p(−1, j) = p(1, j−1)` and `p(j, −1) = p(j−1, 1)`, so `BFTCaseDIneq` contains only the other three.

Where the formal proof is organized differently from ACPP's text:

- **Connected components.** ACPP: "comparison probabilities within a component are unchanged". Lean proves it for any convex block `K` (every element outside `K` is above all of `K` or below all of it): restriction to `K` maps the linear extensions of `α` onto those of `K`, with fibres of equal size (`prob_blockRestrict`). A connected component of `G(P)` is such a block.
- **Claim 4.3.** ACPP factors `e(P) = e(P[L′]) e(P[U′]) (1 + r + s)`. Lean counts on the event `A = {x ≺ y ≺ z}` instead. Let `X` be the event that `x` follows all of `L`, and `Z` the event that `z` precedes all of `U`.
  - Exchanging the parts above `y` of two extensions in `A` gives `P[A∩X∩Z] P[A] = P[A∩X] P[A∩Z]` (`prob_independent`).
  - Adjacent exchanges give `P[A∩X] = p` and `P[A∩Z] = p′`, so `t = P[A∩X∩Z]` satisfies `t(1 − p − p′) = pp′`.
  - The union bound gives `α ≥ 1 − P[X] = 1 − 2p − t ≥ V(a)` (`alpha_ge`, `vfun_le`), and `β` likewise.
- **`x = v_m`.** ACPP: "every element of `L` occurs before `x` in that order". Lean proves that the elements below `y` are exactly the first `k` of the height order (`TripleShape.card_lt_y`).

## II.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The ten new modules, in import order:

- `Expect`: expectations, `height`, `pairBalance`.
- `Defs`: the transcriptions.
- `Swap`: adjacent exchanges.
- `Component`: blocks and the connected reduction.
- `CaseD`: numeric bounds on `√5`, `e⁻¹` and `c₀`; Corollary 2.2; Lemma 2.4.
- `Dual`: the dual poset.
- `Structure`: Lemmas 3.1 and 3.2.
- `ChooseTriple`: Lemma 4.1.
- `Displacement`: Lemma 4.2.
- `Theorem13`: §4.3 and the final assembly.

`Main` imports `ACPP/Theorem13` and proves `headline_of_cited`, so the default target builds all of them.

## II.4 Fresh build (final sources, empty output directory, warnings as errors)

Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, in dependency order:

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `MathProofs/PosetPairShuffle` | 0 | 1.81 s | 3.43 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Statement` | 0 | 0.84 s | 2.14 GB | `95ef323ddb1c4031` |
| `PosetSharedMiddle/Extension` | 0 | 1.24 s | 3.38 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.28 s | 3.38 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.71 s | 3.40 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.28 s | 2.23 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.23 s | 3.37 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.33 s | 3.40 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.18 s | 3.38 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.95 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.21 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.33 s | 3.42 GB | `e04515ecdc026605` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.23 s | 3.40 GB | `231f9defeee89fd4` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.41 s | 3.41 GB | `20b1aaf585add4db` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.45 s | 3.45 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.57 s | 3.60 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.29 s | 3.41 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.56 s | 3.56 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.06 s | 3.53 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.60 s | 3.63 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.38 s | 3.53 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/Main` | 0 | 1.19 s | 3.49 GB | `9b2843b99a4e2aba` |

The eleven Part I modules other than `Main` have the same hashes as in §I.3.

## II.5 Axiom audit

The driver `Audit318b.lean` (Appendix C, SHA-256 `b89a3fb1…b76d`) imports `MathProofs.PosetSharedMiddle.Main` and prints the axioms of every new headline lemma, plus the final statements. Output, exit 0:

```
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametric_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametricConnected_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppTheorem13' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametric_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppCorollary22' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma24' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftR_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftR_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma31' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bft_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma32' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma41' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.lemma42_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma42' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.prob_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.alpha_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.beta_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.height_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.height_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.claim44' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.le_maxDisp_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.q2_le_expBefore' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_blockRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.balance_le_of_isBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isBFTTriple_toDual' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairBalance_eq_half_of_card_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_acppParametric' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_cited : CitedInputs → ACPPLemma23 → Headline
acppTheorem13 : CitedInputs → ACPPLemma23 → ACPPTheorem13
acppParametric_of_cited : CitedInputs → ACPPLemma23 → ACPPParametric
def PosetSharedMiddle.CitedInputs : Prop :=
KahnLinial ∧ BFTCasesAB ∧ BFTCaseDIneq
def PosetSharedMiddle.ACPPLemma23 : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseC x y z → 67 / 242 < max (pairBalance x y) (pairBalance y z)
```

## II.6 Source scan (forbidden constructs)

The command of §I.5, extended to `lean/MathProofs/PosetSharedMiddle/ACPP/*.lean`, finds no matches (grep exit 1).

## II.7 Independent kernel replay (`leanchecker`)

The same command as §I.6, run against the oleans of §II.4:

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.50 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.29 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.35 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.46 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.33 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.36 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.47 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.30 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.26 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.55 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## II.8 Negative controls

`Neg318b.lean` (Appendix D, SHA-256 `a9fcf8a5…0c59`) postulates `ACPPLemma23` and proves `CitedInputs` with `sorry`. Output, exit 0:

```
Neg318b.lean:5:8: warning: declaration uses `sorry`
'neg_headline_23' depends on axioms: [neg_lemma23, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [neg_lemma23, propext, sorryAx, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved input shows up in `#print axioms`, while the theorems of §II.5 show only the standard three.

## II.9 Continuous integration

The same workflow as §I.8. Every commit of the PR since Part I passed, on both events:

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `d61a5117c` (Part I's last) | push | [48543592435](https://github.com/derekblair/math-proofs/actions/runs/48543592435) | success | 12:14:54 → 12:17:17 |
| `d61a5117c` | pull_request | [48543604821](https://github.com/derekblair/math-proofs/actions/runs/48543604821) | success | 12:14:59 → 12:20:34 |
| `7f1aef190` (merge) | push | [48545786329](https://github.com/derekblair/math-proofs/actions/runs/48545786329) | success | 12:27:36 → 12:34:44 |
| `7f1aef190` | pull_request | [48545795831](https://github.com/derekblair/math-proofs/actions/runs/48545795831) | success | 12:27:40 → 12:31:39 |
| `d26e51fc3` | push | [48553363889](https://github.com/derekblair/math-proofs/actions/runs/48553363889) | success | 13:10:41 → 13:13:42 |
| `d26e51fc3` | pull_request | [48553370118](https://github.com/derekblair/math-proofs/actions/runs/48553370118) | success | 13:10:43 → 13:13:50 |
| `4a469de1e` | push | [48555914979](https://github.com/derekblair/math-proofs/actions/runs/48555914979) | success | 13:24:27 → 13:27:18 |
| `4a469de1e` | pull_request | [48555925807](https://github.com/derekblair/math-proofs/actions/runs/48555925807) | success | 13:24:31 → 13:27:32 |
| `bf755a81c` | push | [48557128209](https://github.com/derekblair/math-proofs/actions/runs/48557128209) | success | 13:30:55 → 13:33:39 |
| `bf755a81c` | pull_request | [48557140411](https://github.com/derekblair/math-proofs/actions/runs/48557140411) | success | 13:30:59 → 13:33:41 |

The log of run 48557128209 (final Lean sources) was downloaded with `gh run view 48557128209 --log` and checked:

- It ends with `Build completed successfully (18470 jobs)`.
- It builds `MathProofs.PosetSharedMiddle.Main` and the eight ACPP modules downstream of the files changed since the previous run, and replays the rest from Lake's cache.
- It contains no `declaration uses 'sorry'`.
- Apart from Lake's repository-wide module-system notice (§I.8), it shows no warning or error on these files.

The commit that adds this Part II changes no Lean file, so its own CI runs are not listed.

## II.10 Paper

- **What it claims now.** The abstract, §1 and §13 say that the margin is proved only conditionally, from the four inputs. New: §11, "The argument of Aires, Chan, Pak and Panova", with:
  - Definition 11.1: the four inputs, with sources;
  - Theorem 11.2: `acppParametric_of_cited`;
  - Corollary 11.3: `headline_of_cited` and `acppTheorem13`;
  - a proof outline that records where the formal proof is organized differently (§II.2).

  The Lean table in §12 gains eight rows. §13 adds that the inputs are transcribed from ACPP and were not compared with [BFT95] or [KL91]. [KL91] is added to the references.
- **Build.** As in §I.12, in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0. The TeX log has no warnings, overfull or underfull boxes, or undefined references. A second build in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `33ed3a8961682977cca366af1709632e9e088f8b9199c8e47efcd871fe1f5207`
  - `paper.pdf` SHA-256: `8cedcd29b8668ff1162667320ab1636ed5f3831ae0cfed7c54d2c1bf5d5672f6`
  - 9 pages, US letter.
- **Visual check.** All 9 pages were rendered with `pdftoppm -r 60` and inspected; the changed pages (1, 2, 7, 8, 9) were read in full.

## II.11 The exact remaining gap

`headline_of_cited : CitedInputs → ACPPLemma23 → Headline`. The hypotheses, as transcribed in `ACPP/Defs.lean` with ACPP's wording:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91, p. 365] and [AK25a, Cor. 5.1(b)]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`.
- `BFTCasesAB` ([BFT95, Thms 4.1, 4.2]): a BFT triple in Case A or B has `P[f(y) < f(x)] ≥ 1/3`.
- `BFTCaseDIneq` ([BFT95, (5.2), (5.5), (5.7)–(5.8)], as quoted in ACPP (2.1)–(2.2)): a BFT triple in Case D has `2a₂ + 2a₃ ≤ S`, `4a₁a₃ ≤ a₂²` and `7 ≤ 9S + 7a₁ + 3a₂ + 3a₃`.
- `ACPPLemma23` (ACPP Lemma 2.3): a BFT triple in Case C has `max{δ(P; x, y), δ(P; y, z)} > 67/242`.

`CitedInputs` is the conjunction of the first three. These four statements are exactly what ACPP v2's proof of Theorem 1.3 uses and §§2–4 do not prove.

This gap is smaller than Part I's. `acppParametric_of_cited` derives `ACPPParametric` from it, so what remains unformalized is four specific statements about BFT triples and pairs, in place of the whole argument of §§2–4.

Of the brief's target list, two items are not formalized:

- Lemma 2.1 is the Kahn–Linial bound, which [KL91] proves with the Brunn–Minkowski inequality.
- Lemma 2.3's proof in Appendix A rests on [BFT95]: Lemma 6.2 (for (A.1)), the packing lemma 2.2 (for (A.5)), the monotonicity lemma 2.3, and the formulas (2.9)–(2.10). It also rests on the packed sequences of [KS84, §3].

The two other [BFT95] inputs, Theorems 4.1 and 4.2 and the three Case D inequalities, are cited by ACPP without proof.

Closing the gap means formalizing those results. If any of the four transcriptions were stronger than the source, the conditional theorems could be vacuous. They were checked by hand against ACPP v2, but not against [BFT95] or [KL91].

## II.12 Files changed by this lane

- Merge of `master` (`7f1aef190`): `CONTENTS.md` (conflict, union), plus master's own changes.
- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `Expect`, `Defs`, `Swap`, `Component`, `CaseD`, `Dual`, `Structure`, `ChooseTriple`, `Displacement`, `Theorem13`.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/Theorem13`, adds `headline_of_cited`, and updates the module docstring.
- `CONTENTS.md`: the #318 entry now names `headline_of_cited` and the four inputs.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md`.

## Appendix C: `Audit318b.lean` (SHA-256 `b89a3fb159fdedeb12950b2862c6cec26bec0e20550f3248a22b8032c62fb76d`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_cited
#print axioms acppParametric_of_cited
#print axioms acppParametricConnected_of_cited
#print axioms acppTheorem13
#print axioms acppParametric_of_connected
#print axioms acppCorollary22
#print axioms acppLemma24
#print axioms bftR_ge
#print axioms bftR_nonneg
#print axioms acppLemma31
#print axioms bft_structure
#print axioms acppLemma32
#print axioms acppLemma41
#print axioms lemma42_param
#print axioms acppLemma42
#print axioms TripleShape.prob_independent
#print axioms TripleShape.alpha_ge
#print axioms TripleShape.beta_ge
#print axioms TripleShape.height_x
#print axioms TripleShape.height_z
#print axioms claim44
#print axioms le_maxDisp_of_first
#print axioms q2_le_expBefore
#print axioms prob_blockRestrict
#print axioms balance_le_of_isBlock
#print axioms isBFTTriple_toDual
#print axioms pairBalance_eq_half_of_card_two
#print axioms headline_of_acppParametric
#print axioms components
#check @headline_of_cited
#check @acppTheorem13
#check @acppParametric_of_cited
#print CitedInputs
#print ACPPLemma23
```

## Appendix D: `Neg318b.lean` (SHA-256 `a9fcf8a56fc30338e77eb096c35a7baa763bae73fbc769e9f5e4a5fe73390c59`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_lemma23 : ACPPLemma23
theorem neg_headline_23 (h : CitedInputs) : Headline := headline_of_cited h neg_lemma23
theorem neg_sorry_cited : CitedInputs := sorry
theorem neg_headline_sorry : Headline := headline_of_cited neg_sorry_cited neg_lemma23
#print axioms neg_headline_23
#print axioms neg_headline_sorry
```
