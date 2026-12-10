# VERIFY-318: bounded-range poset balance, shared middle-anchor budget

PR #318, "Strengthen the bounded-range poset balance margin". Branch: `brian/poset-shared-middle-budget-20261207`. Report: `research/reports/2026-12-07-poset-shared-middle-budget/`.

## Verdict history

| Date | Lane | Head examined | Verdict |
|---|---|---|---|
| 2026-12-09 | `math-verify-318` | `3c244ca7e` | **FAIL headline bar.** The lane brief of `math-formalize-318` summarizes the result as: "3 Lean files hold numerical ingredients only, no poset margin statement; builds/axioms/PDF passed." That lane's own report was never committed: no `VERIFY-318.md` existed on any ref on 2026-12-10. So this one-line summary is the only record of it, and it is kept here unchanged. |
| 2026-12-10 | `math-formalize-318` | `3aa0c35ea`; the Lean sources are final as of `45714a532` | **PARTIAL.** The definitions and the headline statement are in Lean. All four new ingredients of the PR are kernel-checked: the shared middle-anchor budget, the marked-path bound, the first-vertex bound and the margin arithmetic. So is the reduction `ACPPParametric → Headline`. The headline itself is **not** proved: it rests on `ACPPParametric`, the unformalized argument of Aires–Chan–Pak–Panova v2, §§2–4, stated in Lean as an explicit hypothesis (§I.13). Report: Part I. |

The 2026-12-09 FAIL concerned the state before this lane: three standalone files of scalar binomial lemmas, and no poset statement. Part I supersedes it where they differ. The PR's dated evidence ledger (`README.md`, `VERIFICATION.md`, pinned in `SHA256SUMS`) is left byte for byte. Its line "no new Lean certificate" describes 2026-12-07.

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
