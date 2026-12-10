# VERIFY-331: sunflower balanced-pair criterion and sharp marked-antichain order floor

**Verdict: PASS at the verified-Lean-proof + paper-PDF bar, scoped to the certificate layer.**

- The PR's only Lean file, `SunflowerBalance.lean`, holds six theorems. It builds from a
  clean state on the repository pin and on the README's versions.
- It has zero `sorry`, `admit`, `native_decide` or `axiom` declarations and uses only the
  standard axioms.
- The kernel replay (`leanchecker`) passes.
- `paper.pdf` is built: 11 pages.

**What this PASS does not cover. Read this before merging.**

- **None of the three headline theorems is Lean-verified.** These are the five-mark and
  three-mark sunflower criteria, the class eliminations (`k > t!·4^t`, t≤1/k≥3, t=2/k≥9,
  and the width corollaries), and the sharp floor `2k/(k+2)!`. No poset, linear extension,
  probability, sunflower or conditioning appears in the Lean.
- **The Lean checks only the final step of each argument.** That is the finite
  linear-programming certificate ending the sunflower proofs, lifted to arbitrary finite
  nonnegative mixtures, plus the inequality `2k ≤ (s+1)(k−s+1)` used in the floor proof.
  The README says exactly this (line 66), so nothing is misrepresented.
- **One ingredient of the class eliminations is separately Lean-verified.** The directional
  shuffle bound is the already-merged `PosetFiber.choose_bound_for_rank_extensions`
  (commit `c7e7d49ef`). I rebuilt it here (§5.3).
- **The sharp floor depends on a written lemma in an open draft.** That is the localization
  lemma of the open, unmerged draft #329, whose own status line says the localization is
  "written … awaiting independent review".
- **The README says the sunflower criterion's independent review is still owed** (lines 3
  and 69).
- If "Lean proof verified" means "the headline theorems are Lean-verified", this PR
  **does not** meet the bar. Closing that gap needs a poset-level formalization, not a
  verification lane.

In the repository's vocabulary, the six Lean statements are proved exactly as stated. The
structural theorems are written results. Do not record them as `[PROVED]` in the Lean sense,
because no Lean statement of them exists. I read the written proofs in full and found no
gap. That reading, plus the exhaustive small-case checks in §5.5, is supporting evidence
only.

- **Verification:** 2026-12-09 on nibbles, in a detached worktree at the PR #331 head
  `64f54e6980ea099a25615ecc264932562ded2fc4`. `git rev-parse HEAD` and
  `gh pr view 331 --json headRefOid` agree. Base `master`.
- **Dossier:** `research/reports/2026-12-07-sunflower-balance/`.
- **PR review gate:** none (per the brief).

| Brief task | Result |
|---|---|
| 1. Claimed theorems and scope | **Three written structural theorems** plus a **certificate-only Lean layer**. The README states this honestly (line 3: "full poset-level Lean formalization and independent review still owed"). There is no `PROOF` file; the README's "Proof" paragraphs are the prose proof. |
| 2. Fresh build of every dossier `.lean` file | **PASS.** 1/1 file. Exit 0 on Lean 4.35.0 + Mathlib `56a00585` (repository pin). Exit 0 on Lean 4.34.1 + Mathlib `d13f23b7` (README versions). The two outputs are byte-identical. No stale oleans existed to remove, and no shadowing build products existed. |
| 3. `sorry`/`admit`/`native_decide`/`axiom` | **PASS.** 0 hits in the source grep and both build logs. The environment scan finds 15 module constants and 0 axioms. |
| 4. `#print axioms` | **PASS.** Every theorem's axiom set is a subset of `[propext, Classical.choice, Quot.sound]`. |
| (extra) Kernel replay | **PASS.** `leanchecker SunflowerBalance` exits 0; both negative controls exit 1. |
| 5. Statement fidelity | The Lean is **faithful to what the README says it checks**, and it is not vacuous: the strict `>1/3` hypotheses are load-bearing, and I proved witnesses for this. **FLAGGED:** it does not formalize any headline theorem, and `two_star_denominator` is elementary arithmetic. See §5. |
| 6. `paper.pdf` | **PASS.** 11 pages, 126,285 bytes, SHA-256 `7ffda5ef12fe7f156cacbff9140c177baca05c86429878f4bbf5ac349f5a0f17`. Renders under pdfinfo, pdftotext, pdftoppm and Ghostscript; I inspected every page. |
| 7/8. Receipt and handoff | This file. `paper.tex`, `paper.pdf` and `VERIFY-331.md` are left **uncommitted**. |

---

## 1. Claimed theorems and exact scope (task 1)

I read the whole dossier:

- `README.md` (70 lines);
- `SunflowerBalance.lean` (99 lines);
- `sunflower_balance_replay.py`;
- `maximal_antichain_floor.py`.

There is no `PROOF` file.

The README's status line (line 3): *"written structural theorems and exact supporting Lean
certificates; full poset-level Lean formalization and independent review still owed. These
are partial progress toward the 1/3–2/3 conjecture, not its resolution, and no publication
priority is claimed."*

**Setting (README line 5).**

- P is a finite poset and A an antichain of k marks.
- M(a) is the set of vertices outside A that are incomparable to a.
- D is the maximum incomparability degree, so |M(a)| ≤ D−k+1.
- "Balanced" means both orders have probability ≥ 1/3 under the uniform linear extension.

| # | Claim (README) | Established by |
|---|---|---|
| C1 | **Five-mark sunflower criterion** (line 9). If (M(a)) over five marks is a sunflower, those marks contain a balanced pair. | **Written** (lines 11–21). The final contradiction is Lean: `five_score` and `five_mixture`. |
| C2 | **Three-mark one-sided criterion** (line 9). A 3-sunflower with equal successor sets (or dually, equal predecessor sets) contains a balanced pair. | **Written** (line 23). The final contradiction is Lean: `three_early_score`, `three_late_score` and `three_mixture`. |
| C3 | **Twins** (line 27). M(a)=M(b) implies Pr = 1/2. | Written. |
| C4 | **Erdős–Rado elimination** (line 29). If each \|M(a)\| ≤ t and k > t!·4^t, there is a balanced pair. | Written, via the classical sunflower lemma and C1/C3. |
| C5 | **Shuffle sufficient condition** (lines 33–38). | Written. Its shuffle bound is the merged Lean theorem `PosetFiber.choose_bound_for_rank_extensions` (§5.3). The L/H set identities are written only. |
| C6 | **Small t** (lines 40–42). t=0 any pair; t=1 and k≥3; t=2 and k≥9. | Written. |
| C7 | **Width corollaries** (line 44). D≥10 and w≥D−1, or D≥3 and w≥D, give a balanced pair. | Written; follows from C6. |
| C8 | **Sharp floor** (line 48). If k≥2 and D≤k, every prescribed mark order has probability ≥ 2k/(k+2)!, with equality attained. | **Written** (lines 50–62), using the localization lemma of draft #329. Only `2k ≤ (s+1)(k−s+1)` is Lean (`two_star_denominator`). |

**Scope classification:** partial results with a certificate-level Lean layer.

- The written theorems are unconditional, apart from C8's dependence on #329's written
  localization lemma.
- They are not an end-to-end formalization, not a priority claim, and not a resolution of
  the 1/3–2/3 conjecture.
- The PR does not inflate this. The commit title begins "Prove", but the README status
  line is explicit about what is and is not formal.

**State of the cited PRs** (read-only `gh pr view`):

| PR | State | Head |
|---|---|---|
| #331 | OPEN | `64f54e6980ea099a25615ecc264932562ded2fc4` (= this worktree) |
| #329 | OPEN | `8405094ab7a5003d7446f8ae40c398f833c3070c` |

---

## 2. Fresh build (task 2)

Build working directory:
`/home/derekblair/projects/math/math-proofs/worktrees/math-verify-331/research/reports/2026-12-07-sunflower-balance`.

Scratch output root, a fresh `mktemp -d`, is written `$B` below:
`/tmp/claude-1000/s/427895431604/scratchpad/math-verify-331-Rj0VvA`.

### 2.1 Pins, toolchains and caches

- **Repository pin**, from `lean/lean-toolchain`, `lean/lakefile.lean` and
  `lean/lake-manifest.json` at the PR head: `leanprover/lean4:v4.35.0` with Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **README versions** (line 66): Lean 4.34.1 with Mathlib `d13f23b7`. This is the same
  README-versus-pin drift that VERIFY-335 and VERIFY-340 recorded. I built on both and
  changed neither the source nor the pins.

The toolchains are existing elan toolchains, invoked by absolute path:

```text
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version     (exit 0)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --version     (exit 0)
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
```

**Mathlib oleans came from existing caches, used read-only through `LEAN_PATH`.** Mathlib
was not rebuilt, downloaded or modified. This worktree has no `lean/.lake`.

- **Repository pin:** the sibling worktree
  `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages`.
  It is the same cache VERIFY-340 used. Its `lake-manifest.json` is byte-identical to this
  PR's (`diff` exit 0). I checked each package with `git -C <pkg> rev-parse HEAD`, and
  every revision equals the manifest:

  | Package | Revision (= manifest) | Built? |
  |---|---|---|
  | mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | yes |
  | plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` | yes |
  | LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` | yes |
  | importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` | yes |
  | proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` | yes |
  | aesop | `4a174c490d8707121c4a9290800489f105d85e07` | yes |
  | Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` | yes |
  | batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` | yes |
  | Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` | no build dir; not imported |

- **README versions:** `/home/derekblair/lean-cache/mathlib-d13f23b7/packages`. Its
  mathlib is at `d13f23b723b8a846827a245b89c10fc7d3f11612`.

### 2.2 Clean state

I scanned the dossier for build products:

```sh
find . -maxdepth 1 \( -name '*.olean' -o -name '*.olean.private' -o -name '*.olean.server' -o -name '*.ilean' -o -name '*.c' -o -name '*.trace' -o -name '*.hash' \) | wc -l
```

**The result was 0**, so there was nothing stale to remove. A search of the whole worktree
and both caches for any `SunflowerBalance*` build product also returned 0, so nothing could
shadow the module. Each build wrote into its own new, empty output directory.

Source identity, unchanged before and after all work (`sha256sum`):

```text
44027136e829563b0a202f857b0fbd1aae0bb2eec8dfd1e81e2904d64e615249  SunflowerBalance.lean
d6f42b095f2a06bd2c43ab006f975863eb8857e20f5ae526df860c5d4cf5d0e9  README.md
c787d6d0c7954d7718c2ab121cac0fa226b01427ab6ccfc81a4fe41b20ac576e  maximal_antichain_floor.py
78955809a522f2af58714c317db45d008baf6197158c35bff0fb40d7ae776371  sunflower_balance_replay.py
```

### 2.3 Required build: repository pin (Lean 4.35.0, Mathlib `56a00585`)

`$LP5` is the 8 built package directories of that cache, each
`/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/<pkg>/.lake/build/lib/lean`,
for `<pkg>` in aesop, batteries, importGraph, LeanSearchClient, mathlib, plausible,
proofwidgets and Qq.

```sh
env ELAN_AUTO_INSTALL=0 LEAN_PATH="$LP5" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --trust=0 -DwarningAsError=true \
  -o $B/pin/SunflowerBalance.olean -i $B/pin/SunflowerBalance.ilean SunflowerBalance.lean
```

**Exit code: 0** (49 s). Complete output (`$B/build-pin.log`):

```text
'SunflowerBalance.five_score' depends on axioms: [propext]
'SunflowerBalance.five_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunflowerBalance.three_early_score' depends on axioms: [propext]
'SunflowerBalance.three_late_score' depends on axioms: [propext]
'SunflowerBalance.three_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunflowerBalance.two_star_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh products: `SunflowerBalance.olean` (444,216 bytes) and `.ilean` (10,502 bytes).

### 2.4 Additional build: README versions (Lean 4.34.1, Mathlib `d13f23b7`)

`$LP4` is the same 8 package directories, taken under
`/home/derekblair/lean-cache/mathlib-d13f23b7/packages/<pkg>/.lake/build/lib/lean`.

```sh
env ELAN_AUTO_INSTALL=0 LEAN_PATH="$LP4" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean -j1 --trust=0 -DwarningAsError=true \
  -o $B/readme/SunflowerBalance.olean -i $B/readme/SunflowerBalance.ilean SunflowerBalance.lean
```

**Exit code: 0** (51 s). `cmp $B/build-pin.log $B/build-readme.log` reports the two logs
**byte-identical**: the same six axiom lines and nothing else.

**Result: 1/1 dossier Lean files freshly built, exit 0, on both pins, with `--trust=0` and
warnings as errors.**

---

## 3. Forbidden constructs (task 3)

In this environment `grep` is a shell function, so the receipts call GNU grep explicitly as
`/usr/bin/grep`. All commands ran in the dossier directory.

| Command | Exit | Output |
|---|---|---|
| `/usr/bin/grep -nwE 'sorry\|admit\|native_decide\|axiom' SunflowerBalance.lean` | 1 | none |
| `/usr/bin/grep -nE '\b(sorry\|admit\|native_decide\|axiom\|sorryAx)\b' SunflowerBalance.lean` | 1 | none |
| `/usr/bin/grep -niE 'warning\|error\|sorry\|admit\|native\|sorryAx' $B/build-pin.log $B/build-readme.log` | 1 | none |
| hygiene: `/usr/bin/grep -nE 'unsafe\|implemented_by\|extern\|opaque\|ofReduceBool\|skipKernelTC\|set_option\|macro\|elab\|syntax\|notation\|attribute\|instance\|@\[\|partial\|private\|axioms\|decide' SunflowerBalance.lean` | 0 | see below |

Exit 1 is grep's no-match result. The hygiene grep matches only these lines:

- line 7, `instance … : Decidable (Valid e l) := inferInstanceAs …`, an ordinary `Decidable`
  instance;
- lines 16, 47 and 51, kernel `decide` (not `native_decide`);
- lines 93–98, the six `#print axioms` commands.

**Counts: `sorry` 0, `admit` 0, `native_decide` 0, `axiom` declarations 0, build warnings
0.**

---

## 4. Axioms (task 4) and kernel replay

### 4.1 From the build

The source runs `#print axioms` on all six theorems. §2.3 gives the complete output, which
is identical on both pins.

- `five_score`, `three_early_score` and `three_late_score` use only `propext`. They are
  kernel `decide`.
- `five_mixture`, `three_mixture` and `two_star_denominator` use
  `[propext, Classical.choice, Quot.sound]`.

### 4.2 By importing the fresh olean

The scratch file `$B/Audit.lean` is not part of the dossier. It imports `SunflowerBalance`
and does the following:

- runs `#check` on all six theorems and `#print` on the four definitions;
- runs `#print axioms` on all six;
- recounts the patterns with `#eval`;
- proves non-vacuity and tightness witnesses (§5.2);
- instantiates `three_mixture` with `early` and `late` (§5.2);
- lists the module's constants by kind (`env.header.moduleData`).

```sh
cd $B && env ELAN_AUTO_INSTALL=0 LEAN_PATH="$B/pin:$LP5" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 Audit.lean
```

**Exit code: 0** (9 s). Complete output (`$B/audit-pin.log`):

```text
five_score : ∀ (e l : Fin 6), Valid e l → signed e l 0 + 2 * signed e l 1 + 2 * signed e l 2 + signed e l 3 ≤ 2
@five_mixture : ∀ {Ω : Type u_1} [inst : Fintype Ω] (e l : Ω → Fin 6) (w : Ω → ℝ),
  (∀ (x : Ω), Valid (e x) (l x)) →
    (∀ (x : Ω), 0 ≤ w x) → (∀ (i : Fin 4), (∑ x, w x) / 3 < ∑ x, w x * ↑(signed (e x) (l x) i)) → False
three_early_score : ∀ (e : Fin 4), early e 0 + 2 * early e 1 ≤ 1
three_late_score : ∀ (l : Fin 4), 2 * late l 0 + late l 1 ≤ 1
@three_mixture : ∀ {Ω : Type u_1} [inst : Fintype Ω] (w : Ω → ℝ) (s : Ω → Fin 2 → ℤ) (a b : ℝ),
  (∀ (x : Ω), 0 ≤ w x) →
    0 ≤ a →
      0 ≤ b →
        a + b = 3 →
          (∀ (x : Ω), a * ↑(s x 0) + b * ↑(s x 1) ≤ 1) → (∀ (i : Fin 2), (∑ x, w x) / 3 < ∑ x, w x * ↑(s x i)) → False
two_star_denominator : ∀ (k s : ℕ), 1 ≤ s → s < k → 2 * k ≤ (s + 1) * (k - s + 1)
def SunflowerBalance.Valid : Fin 6 → Fin 6 → Prop :=
fun e l => e ≠ l ∨ ↑e = 5
def SunflowerBalance.signed : Fin 6 → Fin 6 → Fin 4 → ℤ :=
fun e l i => if ↑e = ↑i ∨ ↑l = ↑i + 1 then 1 else if ↑e = ↑i + 1 ∨ ↑l = ↑i then -1 else 0
def SunflowerBalance.early : Fin 4 → Fin 2 → ℤ :=
fun e i => if ↑e = ↑i then 1 else if ↑e = ↑i + 1 then -1 else 0
def SunflowerBalance.late : Fin 4 → Fin 2 → ℤ :=
fun l i => -early l i
'SunflowerBalance.five_score' depends on axioms: [propext]
'SunflowerBalance.five_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunflowerBalance.three_early_score' depends on axioms: [propext]
'SunflowerBalance.three_late_score' depends on axioms: [propext]
'SunflowerBalance.three_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunflowerBalance.two_star_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
31
2
'three_early_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'three_late_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
module constants (15):
SunflowerBalance.two_star_denominator._proof_1_1 : theorem
SunflowerBalance.three_late_score : theorem
SunflowerBalance.early : def
SunflowerBalance.five_mixture._simp_1_1 : theorem
SunflowerBalance.Valid : def
SunflowerBalance.late : def
SunflowerBalance.two_star_denominator : theorem
SunflowerBalance.three_mixture : theorem
SunflowerBalance.five_score : theorem
SunflowerBalance.three_early_score : theorem
SunflowerBalance.instDecidableValid : def
SunflowerBalance.five_mixture : theorem
SunflowerBalance.two_star_denominator._proof_1_2 : theorem
SunflowerBalance.instDecidableValid._proof_1 : theorem
SunflowerBalance.signed : def
axiom declarations in module: 0
```

**Every theorem's axiom set is a subset of `{propext, Classical.choice, Quot.sound}`.** There
is no `sorryAx`, no `Lean.ofReduceBool` and no custom axiom. The 15 constants are:

- the 6 theorems;
- 4 definitions (`Valid`, `signed`, `early`, `late`);
- 1 `Decidable` instance;
- 4 auxiliary terms.

### 4.3 Independent kernel replay (extra)

```sh
env PATH=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin:/usr/bin:/bin ELAN_AUTO_INSTALL=0 \
  LEAN_PATH="$B/pin:$LP5" /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker SunflowerBalance
```

| Run | Exit | Output |
|---|---|---|
| main | **0** (3 s) | none |
| negative control: `leanchecker SunflowerBalanceDoesNotExist` | 1 | `uncaught exception: Could not find any oleans for: SunflowerBalanceDoesNotExist` |
| negative control: `LEAN_PATH="$LP5"` without `$B/pin` | 1 | `uncaught exception: Could not find any oleans for: SunflowerBalance` |

The negative controls show `leanchecker` really loaded the fresh olean.

---

## 5. Statement fidelity (task 5)

### 5.1 Mapping

| README claim | Lean declaration | Assessment |
|---|---|---|
| C1 poset steps (direction lemma, conditioning on σ, common window [R,S], uniqueness of exceptional marks, exchangeability, transitive majorities) | **none** | **Not formalized**, as the README says (line 66). |
| C1 finite score: weights (1,2,2,1), every valid first/last pattern scores ≤ 2 (README line 21: "checked exhaustively in Lean across the 31 valid patterns") | `five_score` | **Faithful.** `Valid e l := e ≠ l ∨ e = 5`, with 5 = "absent". The audit confirms exactly 31 valid patterns, maximum score 2. `signed e l i` is the conditioned signed margin of adjacent pair (i,i+1): +1 if i is first or i+1 is last, −1 if i+1 is first or i is last, else 0. This matches README line 17. The `if` order is immaterial on valid patterns, because the two cases are disjoint when e≠l. |
| C1 lift: the unconditional margin is a weighted average; four margins > 1/3 give a contradiction | `five_mixture` | **Faithful.** Arbitrary finite Ω, nonnegative real weights, valid patterns. The hypothesis `(∑w)/3 < ∑ w·signed(i)` for all i is exactly "2Pr−1 > 1/3" multiplied out by the total weight. |
| C2 finite scores: weights (1,2) early, (2,1) late, scores ≤ 1 | `three_early_score`, `three_late_score` | **Faithful.** On three-mark labels (e,l ∈ {0,1,2}, with 3 = absent), `early e i` is the margin of pattern (e, absent) and `late l i = −early l i` is the margin of pattern (absent, l); see README line 17. Checked by `decide`. |
| C2 lift | `three_mixture` | **Faithful but generic.** It is stated for an arbitrary integer score vector `s` and weights a+b=3 satisfying the score bound; it is not tied to `early`/`late` in the file. I instantiated it in the audit as `three_early_mixture` (a=1, b=2) and `three_late_mixture` (a=2, b=1). Both check with standard axioms (§4.2). |
| C8 inequality `(s+1)(k−s+1) ≥ 2k` for 1 ≤ s ≤ k−1 (README line 60) | `two_star_denominator` | **Faithful.** The ℕ subtraction `k−s` is under `s<k`, so no truncation occurs. Elementary (`nlinarith`). |
| C3–C7 and the rest of C8 (localization, structure, counting, star count, sharpness) | **none** | **Not formalized.** |

### 5.2 Flags

**F1 (major; scope): none of the headline theorems is formalized.**

- The poset-level content of C1/C2 (Lemma 3.3 of the paper) is written only, and so are all
  of C3–C8.
- The Lean certifies only the last, finite step: a 31-pattern linear certificate and its
  mixture lift.
- The README states this openly (line 66: "not the entire poset argument").

**F2 (minor): `two_star_denominator` is elementary arithmetic**, and `three_mixture` is not
instantiated in the file. Its instantiation is immediate, and I verified it (§4.2).

**Non-vacuity: PASS.** `five_mixture` and `three_mixture` conclude `False`, so their content
is that the hypotheses are jointly unsatisfiable. The question is whether that holds for a
trivial reason. It does not. The audit proves the following, all with exit 0:

- **`Valid` is load-bearing.** The invalid pattern e=l=1 scores 3 > 2:
  `example : ¬ Valid 1 1 ∧ signed 1 1 0 + 2*signed 1 1 1 + 2*signed 1 1 2 + signed 1 1 3 = 3 := by decide`.
- **The strict `<` is load-bearing; the certificate is tight.** With weights (2,1) on the
  valid patterns (first 0, last 4) and (first 1, last 3), every adjacent weighted margin
  equals exactly (∑w)/3:
  `example : ∀ i : Fin 4, (2 * (signed 0 4 i : ℤ) + 1 * signed 1 3 i) * 3 = (2 + 1) := by decide`.
- **The same holds for three marks.** Weights (2,1) on early patterns 0,1 and (1,2) on late
  patterns 1,2 give margins exactly 1/3:
  `example : ∀ i : Fin 2, (2 * early 0 i + 1 * early 1 i) * 3 = 3 := by decide` and
  `example : ∀ i : Fin 2, (1 * late 1 i + 2 * late 2 i) * 3 = 3 := by decide`.
- **`two_star_denominator` is sharp** at s=1 and s=k−1 (checked for k=5). Its hypotheses
  are satisfiable for every k≥2.

No hypothesis makes any statement trivial. The `False` conclusions are exactly the README's
"contradiction" steps.

### 5.3 The shuffle ingredient (C5) is a merged Lean theorem, rebuilt here

The README's directional shuffle is a known theorem: for incomparable a,b, with
U = down(a)∩inc(b) and V = up(b)∩inc(a), we have Pr(a<b) ≥ 1/C(|U|+|V|,|U|). It is the
merged `PosetFiber.choose_bound_for_rank_extensions`.

- **Location:** `research/dossiers/poset-pair-shuffle/PosetPairShuffle.lean`, SHA-256
  `00b4895d1f46c3ff0a56cff61f25488f8b391dca23c547a8b9008b20f55c53ed`.
- **Provenance:** commit `c7e7d49ef` ("Prove sharp directional sorting bound for finite
  posets"). `git merge-base --is-ancestor c7e7d49ef HEAD` exits 0.
- **Correspondence:** take (x,y)=(b,a). Its `groupB b a` is
  `{z | z = a ∨ (z < a ∧ ¬ z < b)}`, which is U. Its `groupA b a` is
  `{z | z = b ∨ (b < z ∧ ¬ a < z)}`, which is V.
- **Rebuild:**
  `lean -j1 --trust=0 -DwarningAsError=true -o $B/shuffle/PosetPairShuffle.olean PosetPairShuffle.lean`
  with `LEAN_PATH="$LP5"` exited **0** in 8 s. It printed
  `'PosetFiber.choose_bound_for_rank_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]`
  (and the same for `sorted_rank_exists`).
- **What stays written:** the L/H set identities and the t≤2 case analysis that use this
  bound are written only.

### 5.4 Reading of the written proofs (outside the Lean bar)

I read every written argument line by line and rewrote it in full in `paper.tex`. **I found
no mathematical gap.** Points checked specifically:

- **C1 (common window).** If R>0, the vertex z=σ_R realizing R is below some mark a\* and
  lies in M(a) for any a with r(a)<R. Since z∉M(a\*), z is a petal element, so at most one
  such a exists. With ≥3 marks some mark has both r=R and d=S, so R≤S. Conditioning on
  whether the exceptional marks fall outside [R,S], and on their slots, makes the remaining
  marks exchangeable, because every one of them is free on [R,S]. An exceptional mark placed
  inside [R,S] is covered. The conditional margins are as in `signed`.
- **C1/C2 certificates.** I recomputed the full 6×6 score table (Table 1 of the paper). The
  maximum is 2, attained only at non-adjacent first∈{0,1} and last∈{3,4}. The three-mark
  scores are early (1,1,−2,0) and late (−2,1,1,0).
- **C5.** I verified both identities, Pred(a)∖Pred(b) = L_b∖L_a and
  Succ(b)∖Succ(a) = H_a∖H_b, using the direction lemma.
- **C6, t=2.** Lower-only marks have equal successor sets (an element of Succ(a)∖Succ(b)
  would lie in H_b = ∅), so C2 applies. The pigeonhole bound 2+2+4 = 8 holds.
- **C8.**
  - Lowers are pairwise incomparable and uppers likewise.
  - Lower < upper holds unless S_x ⊔ S_y = A, which forces |W| = 2.
  - The product formula for N(π) holds: at most one lower and one upper are displaced, and
    a mark separates them.
  - The injection into two-star orders is correct.
  - In the one-sided case the bound is 2/(k+1)! ≥ 2k/(k+2)!.
  - The exceptional two-vertex case is handled by the star count.
  - Sharpness: degrees (k,k,k,2) give D=k, e = (k+2)!/(2k), and the target order has a
    unique extension.

**Observation (not in the dossier):** C8 uses D ≤ k only through |M(a)| ≤ 1. The paper
states this.

### 5.5 Independent cross-checks (supplementary; not a substitute for Lean)

**Dossier scripts**, re-run with `python3 -I` (no edits):

- `sunflower_balance_replay.py` exits 0 and prints `finite certificate 31 2` and
  `exact DP random sunflower {3 0, 3 1, 5 2} 500` (1,500 configurations).
- `maximal_antichain_floor.py` exits 0. Profiles 8/22/58/132 and orders 16/132/1392/15840
  (17,380 total), with minima `1/6, 1/20, 1/90, 1/504` = 2k/(k+2)! for k=2..5. This matches
  README lines 67–68 exactly.

**Verifier-written exact check** (`$B/indep_check.py`, written independently of the dossier
scripts). It counts linear extensions exactly with a subset DP. It runs over every naturally
labelled poset on n ≤ 7 (which includes every isomorphism type) and over random transitive
closures on n = 8..10. It checks:

- **S3:** for every antichain with k ≥ 2 and D(P) ≤ k, every order has count·(k+2)! ≥
  2k·e(P);
- **S1-5:** every 5 pairwise-incomparable elements whose miss sets (outside them) form a
  sunflower contain a balanced pair;
- **S1-3:** the same for 3, with equal successor sets or equal predecessor sets;
- **SH:** the directional shuffle bound for every ordered incomparable pair;
- **W:** D ≥ 3 and w ≥ D imply some balanced pair.

The generator reproduces the OEIS A006455 counts 1, 2, 7, 40, 357, 4824 and 96428.

On the random n = 8..10 runs the S3 check is capped at k ≤ 6 (environment `KMAX=6`), and
the other checks are uncapped. A first random batch without the cap was stopped and
restarted, because sparse 10-element posets have antichains with k = 8..10 that need up to
10! exact counts each. It reported nothing, and no result from it is used. The exhaustive
n ≤ 7 run had no cap.

| Run | Posets | S3 antichains / orders | S3 equality cases | S1-5 | S1-3 | SH pairs | W cases | Violations | Exit |
|---|---|---|---|---|---|---|---|---|---|
| all naturally labelled, n ≤ 7 (`indep_check.py 7 7 0 1`) | 101,659 | 11,797 / 490,032 | k=2:156, 3:320, 4:540, 5:1008 | 406 | 63,550 | 1,211,206 | 7,476 | **0** | 0 |
| random n = 8..10, seeds 11–16, 1,000 each (`KMAX=6 indep_check.py 0 10 1000 <seed> 8`) | 6,000 | 251 / 1,204 (k ≤ 6) | k=2:14, 3:4 | 17,629 | 32,354 | 148,757 | 587 | **0** | 0 (all six print `ALL CHECKS PASS`) |
| uncapped timing sample, n = 8..10, seed 99 (`indep_check.py 0 10 20 99 8`) | 20 | 1 / 5,040 (k = 7) | — | 1 | 27 | 420 | 1 | **0** | 0 |

The floor is attained with equality for every k ≤ 5 that occurs. This is evidence only, and
weak for large k and t.

### 5.6 Minor README drift (non-blocking, not edited)

- The README names Lean 4.34.1 / Mathlib `d13f23b7`; the repository pin is 4.35.0 /
  `56a00585`. Both builds pass.
- Line 9's three-mark condition, "predecessor sets differ while their successor sets
  coincide", needs only the coincidence. "Differ" is superfluous.
- Line 9 says "five distinct antichain marks". The proof does not need the miss sets to be
  distinct; equal sets give twins anyway.
- Line 69 cites "Peter's written review of the sharp-floor factorization". That review is
  not in the repository, and this verification does not rely on it.
- The README's citation "Proof of Kahn--Saks arXiv:2609.30895v1": arXiv metadata gives
  Max Aires, *Proof of the Kahn Saks Conjecture*.
- The README's citation arXiv:2609.30888v2: arXiv metadata gives Aires, Chan, Pak and
  Panova, *Breaking the Infinite Barrier in the 1/3–2/3 Conjecture*, v2 updated
  2026-10-28. This matches.

---

## 6. Paper PDF (task 6)

**Path:** `research/reports/2026-12-07-sunflower-balance/paper.pdf`

| Property | Value |
|---|---|
| Pages | **11** (US letter, 612 × 792 pt) |
| File size | **126,285 bytes** |
| SHA-256 | **`7ffda5ef12fe7f156cacbff9140c177baca05c86429878f4bbf5ac349f5a0f17`** |
| Source | `paper.tex`, 100% ASCII, SHA-256 `db5bb8ea3421a661a407867e4c59c3ea21d445252db42f1ae8bbf14926393041`, byte-identical (`cmp`) to the compiled copy |
| Metadata | Title "Sunflower certificates for balanced pairs and a sharp order floor for near-maximum marked antichains"; Author "Derek Blair" |

**TeX route.**

- `pdflatex`, `latexmk`, `xelatex`, `lualatex`, `tectonic` (on PATH) and TinyTeX are not
  installed.
- I used the existing **Tectonic 0.17.0** (XeTeX) at
  `/usr/lib/chatgpt/resources/tectonic/tectonic`, the route VERIFY-322 and VERIFY-340
  recorded.
- Nothing was installed. `--only-cached` used the existing `~/.cache/tectonic` bundle, so
  nothing was downloaded.
- The build ran in `$B/tex`, and only `paper.pdf` was copied into the dossier, so no aux or
  log files land there.

```sh
cd $B/tex && /usr/lib/chatgpt/resources/tectonic/tectonic --only-cached --keep-logs --outdir $B/tex paper.tex
```

Final run: **exit 0**. The TeX log has 0 overfull/underfull boxes, 0 LaTeX warnings, 0
undefined references and 0 missing characters.

Earlier iterations fixed:

- a `\newcommand{\prec}` clash;
- five overfull lines (long hashes, verbatim axiom lines, script names);
- one underfull line;
- curly quotes in the axiom listing, now `\textquotesingle`;
- a reversed weight pair in Remark 3.5 for the late three-mark case.

**Render checks, each exit 0:**

- `pdfinfo`
- `pdftotext -layout` (6,280 words)
- `pdftoppm -r 80 -png` (11 pages)
- `gs -q -dNOPAUSE -dBATCH -sDEVICE=nullpage`

I visually inspected every page: no clipping, overlap, missing glyphs or blank pages.

**Contents.**

- Title, author "Derek Blair", date "Draft preprint, 9 December 2026".
- Abstract, ending with a **Scope** paragraph: the structural theorems are written; Lean
  checks only the certificates, their mixture lift and one inequality; the shuffle is a
  separately merged Lean theorem; the sunflower review is pending; no resolution, novelty or
  priority claim.
- §1, Introduction and Status.
- §2, Setting: Lemma 2.1 (direction), the miss classification, sunflowers.
- §3, Theorems 3.1 and 3.2. Lemma 3.3 (common window, with full proof), the margin formula
  (1), Lemma 3.4 (transitive majorities), Table 1 (all 31 scores, computed from the Lean
  `signed`), the proof, and Remark 3.5 (certificate tightness, a verifier observation).
- §4, Lemmas 4.1–4.5 (twins, Erdős–Rado, Corollary 4.3, the shuffle with its Lean
  correspondence, the L/H identities), Theorem 4.6 (t ≤ 1, t = 2) and Corollary 4.7
  (width).
- §5, Theorem 5.1 (floor), Lemma 5.2 (localization, from #329), Lemmas 5.3–5.5 (structure,
  counting, two stars), the proof, Proposition 5.6 (sharpness) and Remark 5.7 (#329's 1/71
  example).
- §6, Formal verification: all six Lean statements in mathematical form; "what this does
  and does not establish"; the pins, build command, full axiom output, constant scan and
  `leanchecker`; the computational evidence, labelled supplementary.
- §7, Status and limitations.
- 13 references:
  - Aires and Aires–Chan–Pak–Panova, with metadata checked against the arXiv API;
  - Brightwell–Felsner–Trotter, Chan–Pak, Erdős–Rado, Fredman, Kislitsyn and Linial;
  - #329 and #331 (titles, states and heads from `gh pr view`);
  - the merged shuffle dossier;
  - Lean 4 and Mathlib.

Remark 3.5 and the observation that C8 uses D ≤ k only through |M(a)| ≤ 1 are verifier
additions. Everything else follows the dossier's argument, with the details written out.

---

## 7. Files changed (task 8) and handoff

New and **uncommitted** (untracked) files in `research/reports/2026-12-07-sunflower-balance/`;
`git status --porcelain` shows exactly these three:

1. `paper.tex`
2. `paper.pdf`
3. `VERIFY-331.md` (this file)

No tracked file was modified. `SunflowerBalance.lean`, `README.md` and both scripts are
byte-identical to the PR head (§2.2). The worktree stays detached at `64f54e69`.

**Merge context, checked read-only at handoff.**

- `gh pr view 331` reports state OPEN, head `64f54e6980ea…` (unchanged),
  `mergeable=MERGEABLE` and `mergeStateStatus=CLEAN`.
- #329, which supplies the localization lemma, remains OPEN at `8405094ab7a5…`.

**Actions not taken.**

- No branch switch, commit, push, PR creation, merge or comment.
- No installs or removals.
- No Mathlib rebuild.
- No writes to the read-only caches (the `math-verify-322` worktree's `.lake`,
  `~/lean-cache/mathlib-d13f23b7`, `~/.cache/tectonic`).
- No home-root files.

**Network use, all read-only:**

- `gh pr view` for #331 and #329;
- one arXiv API query (`export.arxiv.org/api/query?id_list=2609.30888v2,2609.30895v1`)
  for citation metadata.

**Scratch evidence** is under `/tmp/claude-1000/s/427895431604/scratchpad/math-verify-331-Rj0VvA/`:

- `pin/`, `readme/`, `shuffle/`;
- `build-*.log`, `audit-pin.log`, `Audit.lean`, `lc-*.log`;
- `replay.log`, `floor.log`;
- `indep_check.py` and `indep-*.log`;
- `arxiv/q.xml`;
- `tex/`, with `paper.log` and the page PNGs.

Scratch is volatile; this receipt embeds every result the verdict depends on.

**Caveat for re-verification.** The repository-pin oleans come from the
`worktrees/math-verify-322` worktree. If that worktree is removed, re-running §2.3 needs
another `56a00585` cache.

**Disk** (`/`, the build volume):

- 237,699,792,896 bytes free before the builds;
- 237,697,032,192 bytes free at handoff;
- the 100 GB floor was never approached.
