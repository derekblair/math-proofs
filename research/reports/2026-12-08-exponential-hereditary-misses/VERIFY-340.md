# VERIFY-340: exponential hereditary miss bound for marked antichains

**Verdict: PASS at the verified-Lean-proof + paper-PDF bar, scoped to the arithmetic layer.**

- The PR's only Lean file holds six arithmetic theorems. It builds from a clean state on the
  repository pin and on the README's versions.
- It has zero `sorry`, `admit`, `native_decide` or `axiom` declarations and uses only the
  standard axioms.
- `paper.pdf` is built: 8 pages.

**What this PASS does not cover. Read this before merging.**

- The headline result is **not Lean-verified.** That result is the hereditary recurrence
  `F(a,b)` for unbalanced marked antichains (Theorem 4.3 of the paper) and its poset-level
  consequences. No poset, linear extension, probability or varying miss appears in the Lean.
- The six theorems are conditional arithmetic. Their hypotheses encode exactly the
  unformalized poset-level steps (flag F1 in §5).
- The structural theorem is a written proof. It is conditional on the bounded-outside-miss
  criterion of the open, unmerged PR
  [#338](https://github.com/derekblair/math-proofs/pull/338), whose own poset-level
  argument is also only written.
- If "Lean proof verified" is read as "the headline theorem is Lean-verified", this PR does
  not meet the bar. Closing that gap needs a poset-level formalization, not a verification
  lane.

In the repository's vocabulary, the six Lean statements are proved exactly as stated. The
structural theorem is a written, conditional result. Do not record it as `[PROVED]` or
`[CONDITIONAL]` in the Lean sense, because no Lean statement of it exists.

- **Verification:** 2026-12-09 on nibbles, in a detached worktree at the PR #340 head
  `0d2d5779b22254d688feb4a31768298adb354135` (`git rev-parse HEAD` and `gh pr view 340`
  agree). Base `master`.
- **Dossier:** `research/reports/2026-12-08-exponential-hereditary-misses/`.
- **PR review gate:** none (per the brief).

| Brief task | Result |
|---|---|
| 1. Claimed theorems and scope | **Conditional structural theorem (written)** plus an **arithmetic-only Lean checkpoint**. The README states this honestly. There is no `PROOF` file; the README's "Proof" sections are the prose proof. |
| 2. Fresh build of every dossier `.lean` file | **PASS.** 1/1 file. Exit 0 on Lean 4.35.0 + Mathlib `56a00585` (repository pin). Exit 0 on Lean 4.34.1 + Mathlib `d13f23b7` (README versions). No stale oleans existed to remove, and no shadowing build products existed. |
| 3. `sorry`/`admit`/`native_decide`/`axiom` | **PASS.** 0 hits in the source grep, both build logs, and an environment scan (14 module constants, all theorems, 0 axioms). |
| 4. `#print axioms` | **PASS.** Every theorem's axiom set is a subset of `[propext, Classical.choice, Quot.sound]`. `cap_arithmetic` uses none. |
| (extra) Kernel replay | **PASS.** `leanchecker ExponentialMissBound` exits 0; both negative controls exit 1. |
| 5. Statement fidelity | The Lean is **faithful to what the README says it checks**. **FLAGGED:** it does not formalize the headline theorem, and three of the six theorems are trivial given their hypotheses. It is not vacuous. See §5. |
| 6. `paper.pdf` | **PASS.** 8 pages, 100,754 bytes, SHA-256 `cd0a1450d2368f2fcba21e37fa8bafadc33301f607fac752d5879e63635f7758`. Renders under pdfinfo, pdftotext, pdftoppm and Ghostscript; all pages inspected. |
| 7/8. Receipt and handoff | This file. `paper.tex`, `paper.pdf` and `VERIFY-340.md` are left **uncommitted**. |

---

## 1. Claimed theorems and exact scope (task 1)

I read the whole dossier: `README.md` (47 lines) and `ExponentialMissBound.lean` (55 lines).
There is no `PROOF` file.

The README's status line: *"a restricted structural theorem, independent written PASS by
Peter and Quagmire …, with six new Lean supporting arithmetic declarations. The full poset
argument and its use of the bounded-outside-vertex theorem are written, not end-to-end
Lean. No claim of priority or full resolution of the 1/3–2/3 conjecture."*

**Setting.**

- P is a finite poset and A an antichain of marks.
- A *varying miss* of a mark x is an outside vertex incomparable to x but comparable to some
  mark. It is lower or upper, never both (by transitivity).
- A pair is *balanced* if both relative orders have probability ≥ 1/3 in a uniform linear
  extension of the **original** P.

| # | Claim (README) | Established by |
|---|---|---|
| C1 | **Hereditary recurrence.** Caps `F(0,0)=F(1,0)=F(0,1)=1`, `F(2,0)=F(0,2)=2`, `F(1,1)=4`; `F(a,0)=3F(a−1,0)−1` for a≥3, and its dual; `F(a,b)=3[F(a−1,b)+F(a,b−1)]−2` for a,b≥1, a+b≥3. These bound \|A\| for every antichain with no balanced pair and at most a lower and b upper varying misses per mark. | **Written only**, conditional on #338 (exact head `fb6325487cfcad103445436074fad4ba53a91c9d`) and the base caps of #331/#334. Only the final inequalities are Lean (`pure_step`, `mixed_step`). |
| C2 | Unsigned variant: `G(0)=1`, `G(t)≤6G(t−1)−2`, hence `G(t)≤(3·6^t+2)/5`. | Structural step written. The closed form is Lean (`unsigned_closed`). |
| C3 | Signed sum `S_t=Σ_a F(a,t−a)`: `S_2≤8` and `S_t≤6S_{t−1}−2t` for t≥3, hence `S_t≤(168·6^(t−2)+10t+12)/25` for t≥2. Table `S_2..S_5 = 8, 42, 244, 1454`. | Partition and summation written. The closed form is Lean (`signed_sum_closed`), and so are the table values (`cap_arithmetic`). |
| C4 | Near-width: for t≥1, `w≥D−t+1` and `D≥S_t+t` give a balanced pair. D is the maximum incomparability degree; the README does not define it (§5.4). | Counting written. The final inequality is Lean (`near_width_general`). |
| C5 | Improves the t=3/t=4 caps of #334 (72/1264) and #339 (70/1208) to 42/244, and replaces the factorial bound by O(6^t). | Numbers confirmed in the cited READMEs: #334 at `114c8398` (lines 24, 32, 52); #339 at `b9854f44` (lines 15, 17), a README unchanged in its merged head. The factorial bound is #331's `k > t!·4^t` sunflower threshold (#331 README line 29). |

**Scope classification:** partial and conditional. The theorem is a restricted, conditional
structural theorem with an arithmetic Lean checkpoint. It is not an end-to-end
formalization, not a priority claim and not a resolution of the 1/3–2/3 conjecture. The PR
does not inflate this.

**State of the cited PRs** (read-only `gh pr view`, rechecked at handoff):

| PR | State | Head | Present locally? |
|---|---|---|---|
| #331 | OPEN | `64f54e6980ea099a25615ecc264932562ded2fc4` | yes |
| #334 | OPEN | `114c8398fcc0bc745fc081458ed07ebb56ac5a07` | yes |
| #338 | OPEN | `fb6325487cfcad103445436074fad4ba53a91c9d` | yes |
| #339 | **MERGED during this run** at 2026-12-09T21:55:31Z (merge commit `1fe6b5b2d68d663233e38189969753412a4f93da`); final head `1470282ea9ca8c6acbe392a392c6db13d0fabdcb` | see below | earlier head `b9854f44` yes; `1470282e` no |

#339 was OPEN at head `b9854f4436eb…` when I first read it. The read-only GitHub compare
API (`gh api repos/derekblair/math-proofs/compare/b9854f44…1470282e`) shows the final commit
only adds `VERIFY-339.md`, `paper.tex` and `paper.pdf` to that dossier. Its README, and so
the 70/1208 figures, is unchanged. The paper cites #339 as merged.

---

## 2. Fresh build (task 2)

Build working directory:
`/home/derekblair/projects/math/math-proofs/worktrees/math-verify-340/research/reports/2026-12-08-exponential-hereditary-misses`.
Scratch output root, a fresh `mktemp -d`, written `$B` below:
`/tmp/claude-1000/s/316070826792/scratchpad/math-verify-340-fS2JB9`.

### 2.1 Pins, toolchains and caches

- **Repository pin**, from `lean/lean-toolchain`, `lean/lakefile.lean` and
  `lean/lake-manifest.json` at the PR head: `leanprover/lean4:v4.35.0` with Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **README versions:** Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- This README-versus-pin drift is the same one VERIFY-335 recorded (commit `f18ed90cf`,
  `research/reports/2026-12-08-sheehan-uniform-load/VERIFY-335.md`, lines 53–57).
- I built on both pins and changed neither source nor pins.

Toolchain binaries are existing elan toolchains, invoked by absolute path:

```text
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version     (exit 0)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --version     (exit 0)
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
```

**Mathlib oleans came from existing caches, used read-only.** Mathlib was not rebuilt,
downloaded or modified.

- **The cache VERIFY-335 used does not exist on nibbles.** That cache is
  `/home/derekblair/lean-cache/mathlib-56a00585` (VERIFY-335 lines 77 and 113).
- **Searching for a substitute:**
  `find /home/derekblair /tmp /opt -xdev \( -name node_modules -o -name .git \) -prune -o -type f -name 'Mathlib.olean' -print`
  found 21 Mathlib builds. I ran `git -C <package> rev-parse HEAD` on each.
- **Exactly one build is at `56a00585`:** the sibling worktree's
  `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages`.
  I used it through `LEAN_PATH` only.
- **Revisions match the manifest.** Every package revision in that cache matches
  `lean/lake-manifest.json` exactly:

| Package | Repository-pin cache (= manifest) | README cache `/home/derekblair/lean-cache/mathlib-d13f23b7/packages` |
|---|---|---|
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` | `118aa17ee84656b8bd727fef7c458ee8c833385c` |
| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` | `ddf04cf3949fa556442341e87d47f9f6e6074707` |
| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` | `e928b72544873815af278d38681b31c0293588e3` |
| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` | `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` |
| aesop | `4a174c490d8707121c4a9290800489f105d85e07` | `355695d523e41d0554926416cba2a2b3544fbbc9` |
| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` | `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` |
| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` |
| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` (no build dir; not imported) | `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` |

### 2.2 Clean state

I scanned the dossier for build products:

```sh
find . -maxdepth 1 \( -name '*.olean' -o -name '*.olean.private' -o -name '*.olean.server' -o -name '*.ilean' -o -name '*.c' -o -name '*.trace' -o -name '*.hash' \) | wc -l
```

**The result was 0.** No stale oleans existed, so there was nothing to remove.

I also searched both `LEAN_PATH`s and the worktree for any `ExponentialMissBound*` build
product, and **found none.** So nothing could shadow the module. Each build wrote into its
own new, empty output directory.

Source identity, unchanged before and after all work:

```text
77cbb77ecb16e4e514b56d4b41651163c19fcecc36893638856545a1e0c444cb  ExponentialMissBound.lean
b08fb3d06d6c96697c65ee15e2f2ca36179fde801db0f8a28aefd34913068c8c  README.md
```

### 2.3 Required build: repository pin (Lean 4.35.0, Mathlib `56a00585`)

The `LEAN_PATH` (`$LP5`) is the 8 built package directories of the cache:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322/lean/.lake/packages/Qq/.lake/build/lib/lean
```

```sh
env ELAN_AUTO_INSTALL=0 LEAN_PATH="$LP5" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --trust=0 -DwarningAsError=true \
  -o $B/pin/ExponentialMissBound.olean -i $B/pin/ExponentialMissBound.ilean ExponentialMissBound.lean
```

**Exit code: 0** (24 s). Complete output:

```text
'ExponentialMissBound.pure_step' depends on axioms: [propext, Quot.sound]
'ExponentialMissBound.mixed_step' depends on axioms: [propext, Quot.sound]
'ExponentialMissBound.unsigned_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialMissBound.signed_sum_closed' depends on axioms: [propext, Quot.sound]
'ExponentialMissBound.cap_arithmetic' does not depend on any axioms
'ExponentialMissBound.near_width_general' depends on axioms: [propext, Quot.sound]
```

Fresh products: `ExponentialMissBound.olean` (204,032 bytes) and `.ilean` (2,772 bytes).

### 2.4 Additional build: README versions (Lean 4.34.1, Mathlib `d13f23b7`)

`LEAN_PATH` (`$LP4`) is the same 8 package directories, taken from
`/home/derekblair/lean-cache/mathlib-d13f23b7/packages/<pkg>/.lake/build/lib/lean`.

```sh
env ELAN_AUTO_INSTALL=0 LEAN_PATH="$LP4" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean -j1 --trust=0 -DwarningAsError=true \
  -o $B/readme/ExponentialMissBound.olean -i $B/readme/ExponentialMissBound.ilean ExponentialMissBound.lean
```

**Exit code: 0** (49 s). The output is byte-identical to §2.3: the same six axiom lines and
nothing else.

**Result: 1/1 dossier Lean files freshly built, exit 0, on both pins, with `--trust=0` and
warnings as errors.**

---

## 3. Forbidden constructs (task 3)

In this environment `grep` is a shell function, so the receipt commands call GNU grep 3.11
explicitly as `/usr/bin/grep`. All were run in the dossier directory.

| Command | Exit | Output |
|---|---|---|
| `/usr/bin/grep -nwE 'sorry\|admit\|native_decide\|axiom' ExponentialMissBound.lean` | 1 | none |
| `/usr/bin/grep -nE '\b(sorry\|admit\|native_decide\|axiom\|sorryAx)\b' ExponentialMissBound.lean` | 1 | none |
| `/usr/bin/grep -niE 'warning\|error\|sorry\|admit\|native\|sorryAx' $B/build-pin.log $B/build-readme.log` | 1 | none |
| hygiene: `/usr/bin/grep -nE 'unsafe\|implemented_by\|extern\|opaque\|ofReduceBool\|skipKernelTC\|set_option\|macro\|elab\|syntax\|notation\|attribute\|instance\|@\[\|partial\|private\|axioms' ExponentialMissBound.lean` | 0 | only lines 49–54, the six `#print axioms` lines, which the pattern `axioms` matches deliberately |

Exit 1 is grep's no-match result. The word boundaries keep `#print axioms` from counting as
an `axiom` declaration.

**Counts: `sorry` 0, `admit` 0, `native_decide` 0, `axiom` declarations 0, build warnings
0.** `cap_arithmetic` uses kernel `decide`, not `native_decide`, and reports no axioms. The
environment scan in §4.2 also finds 0 axiom declarations among the module's 14 constants.

---

## 4. Axioms (task 4) and kernel replay

### 4.1 From the build

The source runs `#print axioms` on all six theorems. The complete output, identical on both
pins, is in §2.3.

### 4.2 By importing the fresh olean

The scratch file `$B/Audit.lean` is not part of the dossier. It imports
`ExponentialMissBound`, runs `#check` and `#print axioms` on all six theorems, and lists the
module's constants by kind (`env.header.moduleData`).

```sh
cd $B && env ELAN_AUTO_INSTALL=0 LEAN_PATH="$B/pin:$LP5" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true Audit.lean
```

**Exit code: 0.** The first attempt exited 1 because my own scratch `#eval` had an
unannotated counter, inferred as `MessageData`. I fixed it with `: Nat` and reran; no
dossier file was involved.

Complete output (`$B/audit-pin.log`):

```text
ExponentialMissBound.pure_step : ∀ (k r prev : ℕ), k < 3 * r → r ≤ prev → k + 1 ≤ 3 * prev
ExponentialMissBound.mixed_step : ∀ (k r s prevR prevS : ℕ),
  k + 1 < 3 * (r + s) → r ≤ prevR → s ≤ prevS → k + 2 ≤ 3 * (prevR + prevS)
ExponentialMissBound.unsigned_closed : ∀ (G : ℕ → ℕ),
  G 0 ≤ 1 → (∀ (t : ℕ), G (t + 1) + 2 ≤ 6 * G t) → ∀ (t : ℕ), 5 * G t ≤ 3 * 6 ^ t + 2
ExponentialMissBound.signed_sum_closed : ∀ (S : ℕ → ℕ),
  S 2 ≤ 8 →
    (∀ (t : ℕ), 2 ≤ t → S (t + 1) + 2 * (t + 1) ≤ 6 * S t) → ∀ (n : ℕ), 25 * S (n + 2) ≤ 168 * 6 ^ n + 10 * (n + 2) + 12
ExponentialMissBound.cap_arithmetic : 3 * 2 - 1 = 5 ∧
  3 * (4 + 2) - 2 = 16 ∧
    2 * 5 + 2 * 16 = 42 ∧
      3 * 5 - 1 = 14 ∧ 3 * (16 + 5) - 2 = 61 ∧ 3 * (16 + 16) - 2 = 94 ∧ 2 * 14 + 2 * 61 + 94 = 244 ∧ 6 * 244 - 10 = 1454
ExponentialMissBound.near_width_general : ∀ (D w t cap : ℕ), 1 ≤ t → cap + t ≤ D → D ≤ w + t - 1 → cap < w
'ExponentialMissBound.pure_step' depends on axioms: [propext, Quot.sound]
'ExponentialMissBound.mixed_step' depends on axioms: [propext, Quot.sound]
'ExponentialMissBound.unsigned_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialMissBound.signed_sum_closed' depends on axioms: [propext, Quot.sound]
'ExponentialMissBound.cap_arithmetic' does not depend on any axioms
'ExponentialMissBound.near_width_general' depends on axioms: [propext, Quot.sound]
module constants (14):
ExponentialMissBound.signed_sum_closed._proof_1_1 : theorem
ExponentialMissBound.pure_step._proof_1_1 : theorem
ExponentialMissBound.pure_step : theorem
ExponentialMissBound.unsigned_closed._proof_1_1 : theorem
ExponentialMissBound.mixed_step._proof_1_1 : theorem
ExponentialMissBound.signed_sum_closed._proof_1_4 : theorem
ExponentialMissBound.near_width_general : theorem
ExponentialMissBound.signed_sum_closed._proof_1_2 : theorem
ExponentialMissBound.signed_sum_closed._proof_1_3 : theorem
ExponentialMissBound.near_width_general._proof_1_1 : theorem
ExponentialMissBound.signed_sum_closed : theorem
ExponentialMissBound.mixed_step : theorem
ExponentialMissBound.unsigned_closed : theorem
ExponentialMissBound.cap_arithmetic : theorem
axiom declarations in module: 0
```

**Every theorem's axiom set is a subset of `{propext, Classical.choice, Quot.sound}`.** There
is no `sorryAx`, no `Lean.ofReduceBool` and no custom axiom. The 14 constants are the six
theorems plus eight auxiliary `_proof_1_*` terms.

### 4.3 Independent kernel replay (extra)

```sh
env PATH=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin:/usr/bin:/bin ELAN_AUTO_INSTALL=0 \
  LEAN_PATH="$B/pin:$LP5" /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker ExponentialMissBound
```

| Run | Exit | Output |
|---|---|---|
| main | **0** (25.8 s) | none |
| negative control: `leanchecker ExponentialMissBoundDoesNotExist` | 1 | `uncaught exception: Could not find any oleans for: ExponentialMissBoundDoesNotExist` |
| negative control: `LEAN_PATH="$LP5"` without `$B/pin` | 1 | `uncaught exception: Could not find any oleans for: ExponentialMissBound` |

The negative controls show `leanchecker` really loaded the fresh olean. A stray
`leanchecker --help` hung, because `leanchecker` takes module names. I stopped it; it is not
part of any result.

---

## 5. Statement fidelity (task 5)

### 5.1 Mapping

| README claim | Lean declaration | Assessment |
|---|---|---|
| C1 structural recurrence (posets, balance, restriction, induction) | **none** | **Not formalized**, as the README says. |
| #338 criterion and #331/#334 base caps (inputs) | **none** | Not formalized. They enter only as the hypotheses `h` of `pure_step` and `mixed_step`. |
| C1 last step, pure case: `k<3r`, `r≤F(a−1,0)` ⇒ `k≤3F(a−1,0)−1` | `pure_step` | Faithful, in the additive form `k+1≤3·prev`. Trivial given its hypotheses (`omega`). |
| C1 last step, mixed case: `k<3(r+s)−1`, `r≤F(a−1,b)`, `s≤F(a,b−1)` ⇒ `k≤3[…]−2` | `mixed_step` | Faithful, additive form. Trivial given its hypotheses (`omega`). |
| C2 closed form `G(t)≤(3·6^t+2)/5` from `G(0)=1`, `G(t)≤6G(t−1)−2` | `unsigned_closed` | Faithful, multiplied out. `step` over all t ≥ 0 is the README recurrence for t ≥ 1. A genuine induction. |
| C3 closed form from `S_2≤8`, `S_t≤6S_{t−1}−2t` (t≥3) | `signed_sum_closed` | Faithful, reindexed t=n+2. `step` for t ≥ 2 on `S(t+1)` is the README recurrence for t ≥ 3. A genuine induction. |
| C3 table: `F(3,0)=5, F(2,1)=16, S_3=42, F(4,0)=14, F(3,1)=61, F(2,2)=94, S_4=244, S_5=6·244−10=1454` | `cap_arithmetic` | Faithful: `decide` on eight numeral identities, which up to symmetry are the F values with a+b ∈ {3,4} and S_3..S_5. `S_2=8` is not checked; it is hypothesis `h2` of `signed_sum_closed`. |
| C4 final inequality: `cap+t≤D≤w+t−1` ⇒ `cap<w` | `near_width_general` | Faithful. Trivial given its hypotheses (`omega`). The counting step (each mark has at most D−w+1 outside misses) is not formalized. |
| C3 summation `S_t=6S_{t−1}−2t` from the F recurrences | **none** | Written only. I re-derived it and checked it exactly for 3 ≤ t ≤ 39 (§5.5). |

### 5.2 Flags

**F1 (major; scope): the headline theorem is not formalized, and the hypotheses carry all of
its content.**

| Hypothesis | What it encodes |
|---|---|
| `pure_step`'s `h : k < 3*r` | The contrapositive conclusion of the one-sided #338 criterion. |
| `mixed_step`'s `h : k+1 < 3*(r+s)` | The same, for the mixed criterion. |
| `hr`, `hs` | The induction-hypothesis bounds obtained through the restriction lemma. |
| The `step` hypotheses of the two closed forms | The structural and summation recurrences. |

The README says this openly ("conditional on recurrence premises"), so there is no
misrepresentation. It does mean the Lean gives **no assurance** about the poset-level
mathematics.

**F2 (trivial given hypotheses).** `pure_step`, `mixed_step` and `near_width_general` are
single `omega` calls, and `cap_arithmetic` is `decide` on numerals. Only `unsigned_closed`
and `signed_sum_closed` carry real (short) inductive content.

**Non-vacuity: PASS.** Every theorem has satisfiable hypotheses:

- `pure_step`: (k,r,prev)=(2,1,1).
- `mixed_step`: (3,1,1,1,1).
- `unsigned_closed`: G(t)=(3·6^t+2)/5, with equality in `step`.
- `signed_sum_closed`: S_t=Σ F(a,t−a), with equality for t≥2.
- `near_width_general`: (D,w,t,cap)=(10,9,2,8).

The conclusions are not tautologies; for example, `pure_step`'s conclusion fails for k=3,
prev=1. No hypothesis is contradictory.

**Truncated ℕ subtraction does not change any statement's meaning.**

- The inequalities are written additively.
- Every subtraction in `cap_arithmetic` has minuend ≥ subtrahend: 6−1, 18−2, 15−1, 63−2,
  96−2 and 1464−10.
- `w+t−1` is evaluated under `1 ≤ t`.

### 5.3 Dependencies of the written proof (outside the Lean bar; checked first-hand where possible)

- **#338 is quoted correctly.** Its README at head `fb6325487cfc…`
  (`research/reports/2026-12-08-bounded-outside-misses/README.md`) states that
  r,s ≥ 1 with k ≥ 3(r+s)−1 forces a balanced pair. It also states that s=0, r≥1, k≥3r
  suffices, and dually. That matches #340's use. #338's own status line reads "restricted
  written theorem … The poset conditioning and translation to the category score remain
  written mathematics, not a full Lean theorem". It records an independent written review
  (Peter, reply 33).
- **The written argument is sound given #338.** I read it independently: the restriction
  lemma, the induction on a+b, the case split (pure, dual, mixed; r,s ≥ 1 because F ≥ 1)
  and the summation identity are correct. The unsigned variant needs its bound only for
  *lower or upper* z, since a neutral z has M_A(z)=A. The paper states this explicitly.
- **Review status of the base caps is not established.** The README calls them "previously
  reviewed … in #331 and #334", but those PRs' own READMEs say otherwise:
  - #331 at `64f54e69`, line 3: "full poset-level Lean formalization and independent
    review still owed".
  - #334 at `114c8398`, line 3: "The general recurrence and t=4 corollary still need
    crossed written review".

  This lane did not establish their review status.
- **Verifier observation: the #331/#334 dependency can be removed.** This is not in the
  dossier; the paper adds it as Remarks 3.4 and 4.4.
  - `F(1,0)=F(0,1)=1` follows by a short written argument from
    `PosetFiber.choose_bound_for_rank_extensions`. That theorem is merged on master in
    commit `c7e7d49ef` ("Prove sharp directional sorting bound for finite posets"), which
    `git merge-base --is-ancestor` confirms is an ancestor of the PR head, in
    `research/dossiers/poset-pair-shuffle/PosetPairShuffle.lean` (SHA-256
    `00b4895d1f46c3ff0a56cff61f25488f8b391dca23c547a8b9008b20f55c53ed`).
  - The argument: D(v)∖D(u) consists of lower varying misses of u, and U(u)∖U(v) of upper
    varying misses of v.
  - I fresh-built that file on the repository pin:
    `lean -j1 --trust=0 -DwarningAsError=true -o $B/shuffle/PosetPairShuffle.olean PosetPairShuffle.lean`
    exited 0 in 13 s. The forbidden-construct grep exited 1 (no hits).
  - Both the build and an import audit (exit 0) print
    `'PosetFiber.choose_bound_for_rank_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]`.
  - `F(2,0)=2` and `F(1,1)=4` then follow from the recurrence itself, with r=F(1,0)=1
    (and s=F(0,1)=1).
  - **The only unmerged input the structural theorem needs is therefore #338.**
- **Reviews of #340 itself.** The README's reviews ("Peter and Quagmire, R-D/math replies
  57–59") are not in the repository. I could not verify them, and this verification does
  not rely on them.

### 5.4 Minor README drift (non-blocking, not edited)

- The README names Lean 4.34.1 / Mathlib `d13f23b7`; the repository pin is 4.35.0 /
  `56a00585`. Both builds pass.
- The README never defines `D`. #331/#334/#339 use the maximum incomparability degree, and
  so does the paper.
- The README cites arXiv:1706.04985 as "Sagan". Its arXiv metadata gives Emily J. Olson and
  Bruce E. Sagan, "On the 1/3−2/3 Conjecture".
- The `S_t` closed form is stated for t≥2. C4 at t=1 uses `S_1=2` from the sum definition,
  which is consistent.

### 5.5 Independent cross-checks (supplementary; not a substitute for Lean)

**Exact arithmetic.** `python3 -I $B/arith_check.py` exits 0 and prints `ALL CHECKS PASS`.
It recomputes F from the README definition and checks:

- that `F(2,0)` and `F(1,1)` agree with the pure and mixed recurrences;
- symmetry for a,b < 12;
- `S_t = 6S_{t−1} − 2t` exactly for 3 ≤ t ≤ 39;
- the S closed form exactly (`Fraction`) for 2 ≤ t ≤ 39, and the G closed form for
  0 ≤ t ≤ 39;
- the four Table 2 rows;
- the near-width implication for t = 2..5 over a range of D and w.

It prints:

```text
F rows a=0..5 (b=0..5): [1,1,2,5,14,41] [1,4,16,61,223,790] [2,16,94,463,2056,8536]
                        [5,61,463,2776,14494,69088] [14,223,2056,14494,86962,468148] [41,790,8536,69088,468148,2808886]
S_t, t=0..8: [1, 2, 8, 42, 244, 1454, 8712, 52258, 313532]
G_t, t=0..8: [1, 4, 22, 130, 778, 4666, 27994, 167962, 1007770]
cap_arithmetic values: 5 16 42 14 61 94 244 1454
```

**Randomized exact search on small posets.** `python3 -I $B/poset_sanity.py 240 340` exits
0 (seed 340, 240 s).

- **Posets.** Each poset has k = 2–6 marks and 1 to 11−k outside vertices (3–11 elements).
  Outside vertices attach as lower, upper or neutral at random; the outside order is random;
  the result is transitively closed and rejected if marks become comparable.
- **Method.** Linear-extension counts are exact integers from a subset DP. For each of
  1,228,531 posets, every sub-antichain of size ≥ 2 was tested: 25,761,212 in all, of which
  1,268,509 had no balanced pair.
- **Checks.** On each of those, it checks `|A'| ≤ F(a,b)`, `|A'| ≤ S_t`, and the #338
  criterion directly.
- **Result.** **0 violations.** The largest unbalanced antichain seen had 4 marks. The cap
  was tight only at (a,b)=(2,0) and (0,2), where max |A'| = 2 = F.
- **Limits.** With at most six marks, this is weak evidence for large (a,b).

---

## 6. Paper PDF (task 6)

**Path:** `research/reports/2026-12-08-exponential-hereditary-misses/paper.pdf`

| Property | Value |
|---|---|
| Pages | **8** (US letter, 612 × 792 pt) |
| File size | **100,754 bytes** |
| SHA-256 | **`cd0a1450d2368f2fcba21e37fa8bafadc33301f607fac752d5879e63635f7758`** |
| Source | `paper.tex`, 100% ASCII, SHA-256 `b7c4d2b8769b39da2d76389744b4cfe3faf9106ef8fac45f575929f69fd40314`, byte-identical (`cmp`) to the compiled copy |
| Metadata | Title "An exponential hereditary miss bound for unbalanced marked antichains"; Author "Derek Blair"; PDF 1.5 |

**TeX route.**

- `pdflatex`, `latexmk`, `xelatex`, `lualatex` and TinyTeX are not installed.
- I used the existing **Tectonic 0.17.0** (XeTeX) at
  `/usr/lib/chatgpt/resources/tectonic/tectonic`. This is the route VERIFY-322 records on
  this machine (commit `6dfad5793`, `research/kmedian-p52-convex/VERIFY-322.md` line 304).
- Nothing was installed. `--only-cached` used the existing `~/.cache/tectonic` bundle
  subset, so nothing was downloaded.
- The build ran in `$B/tex`, and only `paper.pdf` was copied into the dossier, so no aux or
  log files land there.

```sh
cd $B/tex && /usr/lib/chatgpt/resources/tectonic/tectonic --only-cached --keep-logs --outdir $B/tex paper.tex
```

Final run: **exit 0**. The TeX log has 0 overfull/underfull boxes, 0 missing characters, 0
undefined references and 0 LaTeX warnings.

Earlier iterations fixed:

- two overfull lines;
- the T1 typewriter font turning `--` into an en dash in the printed command, now written
  `-{}-` and confirmed as `--trust=0` by `pdftotext`;
- curly quotes in the axiom listing, now `\textquotesingle`;
- a float placed inside Lemma 4.2.

A last revision cites #339 as merged, after it merged during this run, and sharpens five
statements:

- the abstract's condition;
- "lower or upper" z in Corollary 5.3;
- "written argument" in the Status paragraph;
- the exact coverage of `cap_arithmetic`;
- the description of what the cited drafts check in Lean.

**Render checks, each exit 0:**

- `pdfinfo`
- `pdftotext -layout` (4,558 words)
- `pdftoppm -r 110 -png` (8 pages)
- `gs -q -dNOPAUSE -dBATCH -sDEVICE=nullpage`

I visually inspected all 8 final pages: no clipping, overlap, missing glyphs or blank pages.

**Contents.**

- Title, author "Derek Blair", date "Draft preprint, 9 December 2026".
- Abstract. It opens the main claim with "Assuming a balance criterion from an earlier
  project draft" and ends with a **Scope** paragraph: the structural theorem is written and
  conditional; only arithmetic is in Lean; no novelty, priority or conjecture claim.
- §1, Introduction, with a Status paragraph.
- §2, Definitions 2.1–2.5 and Lemma 2.2.
- §3, the cited inputs stated as hypotheses (Theorem 3.1 = #338; Theorem 3.3 = base caps),
  Lemma 3.2 (exchangeability, proved) and Remark 3.4.
- §4, Definition 4.1, Table 1, Lemma 4.2 (restriction), Theorem 4.3 (the conditional main
  theorem, proof faithful to the README) and Remark 4.4.
- §5, Corollaries 5.1, 5.3 and 5.4, Proposition 5.2, Table 2 and Remark 5.5 (comparison
  with #334/#339).
- §6, Formal verification. It contains:
  - all six Lean statements in mathematical notation;
  - a "what this does and does not establish" paragraph;
  - the source hash, both toolchains, the build command and the full axiom output;
  - the constant scan, `leanchecker` and its controls;
  - the random search, labelled supplementary.
- §7, status and limitations, the dossier's literature and an AI-preparation note.
- 15 references:
  - the dossier's four literature items (Aires–Kahn, Chan–Pak, Olson–Sagan, Gold
    Certificates), with metadata checked against the arXiv API and the aiXiv abstract page;
  - the classical sources (Kislitsyn, Fredman, Linial, Brightwell–Felsner–Trotter);
  - #331, #334, #338 and #339 (titles and states from `gh pr view`);
  - the merged shuffle dossier, Lean 4 and Mathlib.

Remarks 3.4 and 4.4 are verifier additions (§5.3). Everything else follows the dossier's
argument, with details written out.

---

## 7. Files changed (task 8) and handoff

New and **uncommitted** (untracked) files in
`research/reports/2026-12-08-exponential-hereditary-misses/`; `git status --porcelain` shows
exactly these three:

1. `paper.tex`
2. `paper.pdf`
3. `VERIFY-340.md` (this file)

No tracked file was modified. `ExponentialMissBound.lean` and `README.md` are byte-identical
to the PR head (§2.2). The worktree stays detached at `0d2d5779`.

**Merge context, checked read-only at handoff.**

- `master` advanced during this run, through #339's merge (`1fe6b5b2`).
- `gh pr view 340` reports `mergeable=MERGEABLE`, `mergeStateStatus=CLEAN`.
- #331, #334 and #338 remain OPEN.

**Actions not taken.**

- No branch switch, commit, push, PR creation, merge or comment.
- No installs or removals.
- No Mathlib rebuild.
- No writes to the read-only caches (the `math-verify-322` worktree's `.lake`,
  `~/lean-cache/mathlib-d13f23b7`, `~/.cache/tectonic`).
- No home-root files.

**Network use, all read-only:**

- `gh pr view` for #331, #334, #338, #339 and #340;
- one `gh api …/compare/b9854f44…1470282e`;
- the arXiv API and the aiXiv abstract page, for citation metadata.

**Scratch evidence** is under `/tmp/claude-1000/s/316070826792/scratchpad/math-verify-340-fS2JB9/`:

- `pin/`, `readme/`, `shuffle/`;
- `build-*.log`, `audit-pin.log`, `lc-*.log`;
- `arith_check.py`, `poset_sanity.py` and its log;
- `tex/`, with `paper.log` and the page PNGs.

The olean search list is
`/tmp/claude-1000/s/316070826792/scratchpad/mathlib-oleans.txt`. Scratch is volatile; this
receipt embeds every result the verdict depends on.

**Caveat for re-verification.** The repository-pin oleans come from the
`worktrees/math-verify-322` worktree. If that worktree is removed, re-running §2.3 needs
another `56a00585` cache.

**Disk** (`/`, the build volume):

- 237,757,394,944 bytes free before the builds;
- 237,680,513,024 bytes free at handoff (about 221 GiB);
- the 100 GB floor was never approached.
