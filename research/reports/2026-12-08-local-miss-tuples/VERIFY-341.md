# VERIFY-341: quantitative tuple balance under local varying-miss budgets

**Verdict: FAIL at the verified-Lean-proof + paper-PDF bar (headline bar).**

**Reason:** the headline theorem has **no Lean statement**. The headline theorem is the
README's "Statement": a fixed h-subset H ⊆ A with total-variation distance ≤ ε from uniform,
whenever every mark has at most t varying misses and |A| > B_t. The PR's only Lean file,
`LocalMissTuple.lean`, holds six supporting arithmetic lemmas over ℕ. It has no poset, no
linear extension, no probability, no total variation and no hypergeometric law. The brief
says: "if the headline theorem has no Lean statement, verdict is FAIL at headline bar even if
ingredients verify." The ingredients do verify; that does not change the verdict.

**What passes, at component (checkpoint) scope only. This is not the merge bar.**

- **Lean arithmetic checkpoint: PASS.**
  - It builds from a clean state, exit 0, on the repository pin (Lean 4.35.0) and on the
    README's version (Lean 4.34.1).
  - It has zero `sorry`, `admit`, `native_decide` or `axiom` declarations and zero
    warnings.
  - Every axiom set is a subset of `[propext, Classical.choice, Quot.sound]`.
  - `leanchecker`, `leanchecker --fresh` and the independent checker `nanoda` 0.4.19 accept
    it.
- **`paper.pdf`: built.** 9 pages, 112,832 bytes, SHA-256
  `32bd4b275872f5707fadaa32b3df7bb7f11c3872be68cc4e73b78bafaee82e09`.
- **Written proof: I found no gap.** I re-derived every step (§5.3). Supplementary exact
  computations found no counterexample in 8,811 random posets (§5.4). The dossier itself
  says "Exact draft still needs an independent review."

**What would close the gap.** A Lean formalization of:

- linear extensions of a finite poset;
- the outside-order conditioning, with the witnesses R and S;
- central exchangeability;
- the fiber law of a tuple;
- convexity of total variation;
- the hypergeometric averaging;
- the hereditary induction.

That is new formalization work, not a verification lane.

In the repository's vocabulary, the six Lean statements are proved exactly as stated. The
headline theorem is a written result only. Do not record it as Lean-`[PROVED]`.

- **Verification:** 2026-12-09 (America/Los_Angeles), finished 2026-12-10T02:15Z, on nibbles.
  - Detached worktree at the PR #341 head `5d4c4075e23f6a19d4b219bc099414658b04f62b`;
    `git rev-parse HEAD` and `gh pr view 341` agree.
  - Base `master`; merge-base with `origin/master` is `c8cec2d7c635…`.
  - The PR is **OPEN and a draft**, `MERGEABLE` / `CLEAN`, rechecked at handoff.
- **Dossier:** `research/reports/2026-12-08-local-miss-tuples/`. The PR diff against
  `origin/master` adds exactly `LocalMissTuple.lean` (50 lines) and `README.md` (29 lines).
- **PR review gate:** none (per the brief). For information only: the PR body says "Crossed
  review requested before merge", and the README says "Exact draft still needs an
  independent review".

| Brief task | Result |
|---|---|
| 1. Claimed theorems and scope | **Written theorem plus an arithmetic-only Lean checkpoint.** The README, the PR body and the Lean comment on line 5 state this honestly; nothing is inflated. There is no `PROOF` file; the README's "Fixed outside order" and "Hereditary reduction" sections are the prose proof. **The headline theorem has no Lean statement**, which is FAIL at the headline bar. |
| 2. Fresh build of every dossier `.lean` file | **PASS** (component). 1/1 file. Exit 0 on Lean 4.35.0, the repository pin `lean/lean-toolchain`. Exit 0 on Lean 4.34.1, the README version. No stale build products existed. The file imports core only (`Lean.Elab.Tactic.Omega`), so no Mathlib was involved. |
| 3. `sorry`/`admit`/`native_decide`/`axiom` | **PASS.** 0 hits in the source and in both build logs. 0 build warnings, under `-DwarningAsError=true`. The constant scan finds 0 axiom declarations. |
| 4. `#print axioms` | **PASS.** All six theorems use subsets of `[propext, Quot.sound]`. Three of them use no axioms. Full output is in §4. |
| (extra) Kernel replays | **PASS.** `leanchecker` exits 0 on both builds. `leanchecker --fresh` exits 0. `nanoda` 0.4.19 reports "Checked 1536 declarations with no errors". All negative controls exit 1. |
| 5. Statement fidelity | The Lean is **faithful to what the README says it checks**, and it is not vacuous. **FLAGGED:** <br>• it does not formalize the headline theorem or the fiber lemma; <br>• all six theorems are trivial given their hypotheses; <br>• `cap_closed` covers only an integer growth ratio; <br>• `example_hypergeom` takes the binomial values as numerals. <br>See §5. |
| 6. `paper.pdf` | **Built.** 9 pages, 112,832 bytes, SHA-256 above. Compiled by Tectonic 0.17.0 (XeTeX) with offline cache only, exit 0, clean log. Renders under `pdfinfo`, `pdffonts`, `pdftotext`, `pdftoppm` and Ghostscript, and I inspected all 9 pages by eye. |
| 7/8. Receipt and handoff | This file. `paper.tex`, `paper.pdf` and `VERIFY-341.md` are left **uncommitted** (§7). |

---

## 1. Claimed theorems and exact scope (task 1)

I read the whole dossier: `README.md` (29 lines) and `LocalMissTuple.lean` (50 lines). I
also read the PR body (`gh pr view 341`) and the READMEs of the two drafts it builds on,
[#338](https://github.com/derekblair/math-proofs/pull/338) and
[#340](https://github.com/derekblair/math-proofs/pull/340). Both merged on 2026-12-09, at
22:25:25Z and 22:25:41Z.

**Setting.**

- P is a finite poset and A an antichain of k marks.
- An outside vertex is **lower** (respectively **upper**) if it is below (respectively above)
  some mark. It is never both. Otherwise it is **neutral**.
- A **varying miss** of a mark x is a non-neutral outside vertex incomparable to x.
- TV(H) is the total-variation distance of the law of the order that a uniform linear
  extension of the **original** P induces on H from the uniform law on the h! orders of H.

| # | Claim (README) | Established by |
|---|---|---|
| C1 | **Headline.** Fix h ≥ 2 and 0 < ε < 1, and set B₀ = h − 1, B_{t+1} = ⌈2(h−1)B_t/ε⌉ − 1. If every mark has ≤ t varying misses and \|A\| > B_t, some **fixed** h-subset H ⊆ A has TV(H) ≤ ε. No premise on \|P\|. | **Written only. No Lean statement.** |
| C2 | Growth: B_t ≤ (h−1)[2(h−1)/ε]^t. | Written (one line: ⌈x⌉ − 1 ≤ x). Lean `cap_closed` covers only an integer ratio c = 2(h−1)/ε. |
| C3 | h = 3, ε = 0.1: sufficient sizes 3, 80, 3160, 126360 for t = 0..3. "Upper bounds, not sharp thresholds." | Lean `example_caps` checks the three recurrence steps for c = 40. |
| C4 | Pairs at ε = 1/6: base 12, weaker than the pair-specific base 6. | Written remark. Base 6 is #340's G(t) ≤ 6G(t−1) − 2; 2(h−1)/ε = 12 is checked in §5.4. |
| C5 | **Fixed-outside-order lemma.** Suppose lower outsiders miss ≤ r marks, upper ≤ s, and q = r + s < k. Then: \|E\| ≤ r, \|L\| ≤ s, R ≤ S; central marks are exchangeable; the fiber TV is f(j) = 1 − (h−j)!/h!; TV is convex; hypergeometric padding applies; E f(J) ≤ (h−1)q/k. | Written. In Lean, only the count `k > r + s` (`common_interval_budget`) and the telescoping f(j) ≤ jL (`bounded_increments`). |
| C6 | (k,q,h) = (60,2,3): E f(J) = 233/3540. | Lean `example_hypergeom` (numeral identities). |
| C7 | **Hereditary reduction.** Restrict to the marks missed by a non-neutral z; the budget drops to t; induction gives r = s = B_t; for k ≥ ⌈2(h−1)B_t/ε⌉ the TV is ≤ ε, a contradiction. Base t = 0: exchangeable, so B₀ = h − 1. | Written. In Lean, only the final cleared-denominator inequality (`scaled_charge`). |
| C8 | Prior art: Aires Cor. 5 and Question 1 (arXiv:2609.30895); Aires–Kahn (arXiv:2510.26134). No priority claim. | Checked: §5.5. |

**Scope classification: component/checkpoint.** This is a written theorem with an arithmetic
Lean checkpoint. It is not an end-to-end formalization, not a priority claim, and not a
resolution of the 1/3–2/3 conjecture or of Aires's Question 1. The PR does not inflate this:

- README: "`LocalMissTuple.lean` checks six supporting arithmetic statements, not fibers,
  measures, hypergeometric expectations or the poset theorem".
- PR body: "the probability and poset layers remain written, not end-to-end Lean".
- Lean line 5: "the probability model and hereditary reduction are written".

**Headline bar:** FAIL, because C1 has no Lean statement.

---

## 2. Fresh build (task 2)

- **Build working directory:**
  `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-341/research/reports/2026-12-08-local-miss-tuples`.
- **Scratch output root:** `$B` = `/tmp/claude-1000/s/157657560412/scratchpad/math-verify-341-3X4Ss1`
  (a fresh `mktemp -d`).

### 2.1 Pins and toolchains

**Repository pin.** `lean/lean-toolchain` at the PR head is `leanprover/lean4:v4.35.0`. The
dossier has no `lean-toolchain` of its own.

**README version.** "Core Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52)".

The file imports only `Lean.Elab.Tactic.Omega`, which is core. **No Mathlib is imported,
so none was used, rebuilt or downloaded.** I built on both toolchains and changed neither
the source nor any pin. Both are existing elan toolchains, invoked by absolute path:

```text
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version     (exit 0)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --version     (exit 0)
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
```

### 2.2 Clean state

**Dossier scan.** I scanned the dossier for build products:

```sh
find . -maxdepth 2 \( -name '*.olean' -o -name '*.olean.private' -o -name '*.olean.server' -o -name '*.ilean' -o -name '*.c' -o -name '*.trace' -o -name '*.hash' -o -name '.lake' \) | wc -l
```

The result was **0**. No stale oleans existed, so there was nothing to remove.

**Shadowing scan.** I searched `/home/derekblair/projects`, `/tmp`, `~/.elan` and
`~/lean-cache` for `LocalMissTuple.{olean,ilean}`. The only hits were
`/tmp/claude-1000/s/657064324200/scratchpad/out34/` and `…/out35/`, both dated 2026-12-09
13:36. They belong to another session's private scratchpad.

- **They cannot shadow anything.** Both builds ran with `LEAN_PATH` unset and compiled the
  source directly. The audit and replays used only `LEAN_PATH=$B/pin` or `$B/readme`.
- **I did not delete them,** because they are not my files.

**Source identity**, unchanged before and after all work (`sha256sum -c` OK; `git diff --quiet HEAD` clean):

```text
647d4279ba4230260cbb75c73f690de0dd378d174c499db250c63afa406d51f9  LocalMissTuple.lean   (= README's recorded hash)
4cab9c75a8802ac384ad1c1eda9eab9dbefc6f26bf001d211ae5e248376ef748  README.md
```

### 2.3 Required build: repository pin (Lean 4.35.0)

```sh
env -u LEAN_PATH ELAN_AUTO_INSTALL=0 \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --trust=0 -DwarningAsError=true \
  -o $B/pin/LocalMissTuple.olean -i $B/pin/LocalMissTuple.ilean LocalMissTuple.lean
```

**Exit code: 0** (3.1 s). Complete output (`$B/build-pin.log`):

```text
'LocalMissTuple.common_interval_budget' depends on axioms: [propext, Quot.sound]
'LocalMissTuple.bounded_increments' depends on axioms: [propext, Quot.sound]
'LocalMissTuple.scaled_charge' does not depend on any axioms
'LocalMissTuple.cap_closed' depends on axioms: [propext]
'LocalMissTuple.example_caps' does not depend on any axioms
'LocalMissTuple.example_hypergeom' does not depend on any axioms
```

Fresh products:

- `LocalMissTuple.olean`: 59,064 bytes, SHA-256 `68b8455b7a61b80688f843150f660ca7d6b80093453daca18eb5549a3bc56b6a`.
- `.ilean`: 3,311 bytes, SHA-256 `572dc35b9e1db6597d39958feadf1f700508d4b49b05dada5104f2bd477d9827`.

### 2.4 Additional build: README version (Lean 4.34.1)

This is the same command with the `v4.34.1` binary and output directory `$B/readme`.

**Exit code: 0** (3.0 s). Its output is **byte-identical** (`cmp`) to §2.3.

Products:

- `.olean`: 60,616 bytes, SHA-256 `2d400aa1d0e2c2336b7117720dabb3f0598c8fd82709b3c461858735643dd8e3`.
- `.ilean`: identical to the pin's.

**Result: 1/1 dossier Lean files freshly built, exit 0, on both toolchains, with `--trust=0`
and warnings as errors.** This matches the README's "Author exit 0, standard axioms only".

---

## 3. Forbidden constructs (task 3)

In this environment `grep` is a shell function, so I called GNU grep 3.11 explicitly as
`/usr/bin/grep`. Every command ran in the dossier directory.

| Command | Exit | Output |
|---|---|---|
| `/usr/bin/grep -nwE 'sorry\|admit\|native_decide\|axiom' LocalMissTuple.lean` | 1 | none |
| `/usr/bin/grep -nE '\b(sorry\|admit\|native_decide\|axiom\|sorryAx)\b' LocalMissTuple.lean` | 1 | none |
| `/usr/bin/grep -niE 'warning\|error\|sorry\|admit\|native\|sorryAx' $B/build-pin.log $B/build-readme.log` | 1 | none |
| hygiene: `/usr/bin/grep -nE 'unsafe\|implemented_by\|extern\|opaque\|ofReduceBool\|ofReduceNat\|skipKernelTC\|set_option\|macro\|elab\|syntax\|notation\|attribute\|instance\|@\[\|partial\|private\|axioms\|decide' LocalMissTuple.lean` | 0 | Only lines 37 and 41 (`:= by decide`, kernel `decide`, not `native_decide`) and lines 45–50 (the six `#print axioms` commands). |

Exit 1 is grep's no-match result. **Counts: `sorry` 0, `admit` 0, `native_decide` 0, `axiom`
declarations 0, build warnings 0.**

With `-DwarningAsError=true`, any warning would have failed the build; that includes the
"declaration uses 'sorry'" warning. The environment scan in §4.2 also finds 0 axiom
declarations among the module's 7 constants.

---

## 4. Axioms (task 4) and kernel replays

### 4.1 From the build

The source runs `#print axioms` on all six theorems. §2.3 gives the complete output, which is
identical on both toolchains. **Every set is a subset of `[propext, Classical.choice,
Quot.sound]`.**

- `scaled_charge`, `example_caps` and `example_hypergeom` use **no** axioms.
- `cap_closed` uses only `propext`.

### 4.2 By importing the fresh olean

`$B/Audit.lean` is a scratch file, not part of the dossier:

```lean
import LocalMissTuple
open Lean Elab Command
set_option pp.proofs false
#check @LocalMissTuple.common_interval_budget   -- … and the other five
#print axioms LocalMissTuple.common_interval_budget   -- … and the other five
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LocalMissTuple | throwError "module LocalMissTuple not found"
  let data := env.header.moduleData[idx]!
  -- classify every constant in data.constants as axiom/theorem/def/opaque/…; count axioms
```

Command:

```sh
cd $B && env ELAN_AUTO_INSTALL=0 LEAN_PATH="$B/pin" \
  /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true Audit.lean
```

**Exit code: 0.** Complete output (`$B/audit-pin.log`):

```text
LocalMissTuple.common_interval_budget : ∀ (early late cap k : Nat),
  early ≤ cap → late ≤ cap → 2 * cap < k → early + late < k
LocalMissTuple.bounded_increments : ∀ (f : Nat → Nat) (L : Nat),
  f 0 = 0 → (∀ (j : Nat), f (j + 1) ≤ f j + L) → ∀ (j : Nat), f j ≤ j * L
LocalMissTuple.scaled_charge : ∀ (q cap a d k p : Nat), q ≤ 2 * cap → d * a * (2 * cap) ≤ p * k → d * a * q ≤ p * k
LocalMissTuple.cap_closed : ∀ (u : Nat → Nat) (u0 c : Nat),
  u 0 ≤ u0 → (∀ (t : Nat), u (t + 1) + 1 ≤ c * u t) → ∀ (t : Nat), u t ≤ c ^ t * u0
LocalMissTuple.example_caps : 40 * 2 - 1 = 79 ∧ 40 * 79 - 1 = 3159 ∧ 40 * 3159 - 1 = 126359
LocalMissTuple.example_hypergeom : 30856 + 3306 + 58 = 34220 ∧ (3306 * 4 + 58 * 5) * 3540 = 233 * (6 * 34220)
'LocalMissTuple.common_interval_budget' depends on axioms: [propext, Quot.sound]
'LocalMissTuple.bounded_increments' depends on axioms: [propext, Quot.sound]
'LocalMissTuple.scaled_charge' does not depend on any axioms
'LocalMissTuple.cap_closed' depends on axioms: [propext]
'LocalMissTuple.example_caps' does not depend on any axioms
'LocalMissTuple.example_hypergeom' does not depend on any axioms
module constants (7):
LocalMissTuple.cap_closed : theorem
LocalMissTuple.common_interval_budget._proof_1_1 : theorem
LocalMissTuple.example_caps : theorem
LocalMissTuple.scaled_charge : theorem
LocalMissTuple.bounded_increments : theorem
LocalMissTuple.example_hypergeom : theorem
LocalMissTuple.common_interval_budget : theorem
axiom declarations in module: 0
```

There is no `sorryAx`, no `Lean.ofReduceBool` and no custom axiom. The 7 constants are the
six theorems plus one auxiliary `_proof_1_1`.

### 4.3 Kernel replay: `leanchecker`

Every command used `env PATH=<toolchain>/bin:/usr/bin:/bin ELAN_AUTO_INSTALL=0 LEAN_PATH=<dir>`
and a 300 s timeout:

| Run | Exit | Output |
|---|---|---|
| `leanchecker LocalMissTuple` (4.35.0, `LEAN_PATH=$B/pin`) | **0** (0.39 s) | none |
| `leanchecker LocalMissTuple` (4.34.1, `LEAN_PATH=$B/readme`) | **0** (0.34 s) | none |
| `leanchecker --fresh LocalMissTuple` (4.35.0; replays **all** constants, imports included, into a fresh environment) | **0** (43 s) | none |
| negative control: `leanchecker LocalMissTupleDoesNotExist` | 1 | `uncaught exception: Could not find any oleans for: LocalMissTupleDoesNotExist` |
| negative control: `LEAN_PATH=""` | 1 | `uncaught exception: Could not find any oleans for: LocalMissTuple` |

The negative controls show that `leanchecker` really loaded the fresh olean.

### 4.4 Independent external checker: `nanoda` 0.4.19

This follows the precedent of VERIFY-315/VERIFY-323 on this machine. All binaries are in the
4.35.0 toolchain directory:

- `nanoda_bin`: SHA-256 `cbf13950…`, `-h` prints `nanoda_bin 0.4.19`.
- `leanexport`: SHA-256 `f6a6483d…`.

**Export.** This command exited **0**:

```sh
env PATH=$T5:/usr/bin:/bin ELAN_AUTO_INSTALL=0 LEAN_PATH=$B/pin $T5/leanexport LocalMissTuple -- \
  LocalMissTuple.common_interval_budget LocalMissTuple.bounded_increments LocalMissTuple.scaled_charge \
  LocalMissTuple.cap_closed LocalMissTuple.example_caps LocalMissTuple.example_hypergeom > $B/export/lmt.ndjson
```

The export is 4,370,434 bytes and 85,853 lines, SHA-256
`beaa44b4e9c5b2780e2a037373b8a1c04c81831214bc016d320f242ad5daa1b6`. It records exporter
lean4export 3.1.0 and Lean 4.35.0 `eb6cafb7`, and declares exactly 2 axioms.

**Check.** `nanoda_bin $B/export/nanoda.json` exited **0**. The config:

- permits `["propext", "Classical.choice", "Quot.sound"]`;
- sets `unpermitted_axiom_hard_error: true`;
- turns on both the Nat and String kernel extensions;
- pretty-prints the six theorems.

The output prints all six statements, identical to §4.2, then:

```text
axiom propext {a b : Prop} : Iff a b → Eq a b
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} :
  r a b → Eq (Quot.mk r a) (Quot.mk r b)
Checked 1536 declarations with no errors
```

**Negative control.** The same config permitting only `["Classical.choice"]` exited **1**
with `Error: export file declares unpermitted axiom "propext"`.

---

## 5. Statement fidelity (task 5)

### 5.1 Mapping

| README claim | Lean declaration | Assessment |
|---|---|---|
| C1 headline theorem (posets, extensions, TV, induction) | **none** | **Not formalized.** The README says so. |
| C5 fiber lemma: R ≤ S, \|E\| ≤ r, \|L\| ≤ s, central exchangeability, fiber law f(j), convexity, hypergeometric padding | **none**, apart from the two rows below | **Not formalized.** |
| C5 "k > r+s, so some mark misses neither witness" | `common_interval_budget`: e ≤ c, l ≤ c, 2c < k ⇒ e+l < k | Faithful for r = s = c (the case C7 uses). Trivial (`omega`). |
| C5 f(j) ≤ j(h−1)/h from first-increment domination | `bounded_increments`: f(0)=0, f(j+1) ≤ f(j)+L ⇒ f(j) ≤ jL | Faithful **telescoping** only, over ℕ, after scaling by h!: F(j) = h! − (h−j)!, L = (h−1)(h−1)!. The values of f and the increment comparison (h−j−1)(h−j−1)! ≤ (h−1)(h−1)! are **not** in Lean. A genuine short induction. |
| C7 final inequality: (h−1)q/k ≤ ε when q ≤ 2B_t and k ≥ 2(h−1)B_t/ε | `scaled_charge`: q ≤ 2c, d·a·(2c) ≤ p·k ⇒ d·a·q ≤ p·k | Faithful, with ε = p/d (rational ε) and a = h−1. Trivial (monotonicity). |
| C2 B_t ≤ (h−1)c^t | `cap_closed`: u(0) ≤ u₀, u(t+1)+1 ≤ c·u(t) ⇒ u(t) ≤ c^t·u₀ | Faithful **only for integer c = 2(h−1)/ε**, as in the h=3, ε=0.1 example (c = 40). The general real-ratio claim is written (one line). The "+1" in the hypothesis matches B_{t+1} = c·B_t − 1 for integer c. A genuine induction. |
| C3 3, 80, 3160, 126360 | `example_caps`: 40·2−1 = 79, 40·79−1 = 3159, 40·3159−1 = 126359 | Faithful: `decide` on numerals. That c = 2(h−1)/ε = 40 and B₀ = 2 is not in Lean (trivial). Truncated subtraction is harmless, since every minuend is ≥ 1. |
| C6 E f(J) = 233/3540 | `example_hypergeom`: 30856+3306+58 = 34220 and (3306·4+58·5)·3540 = 233·(6·34220) | Faithful cross-multiplied identity. C(58,3) = 30856, 2·C(58,2) = 3306, C(60,3) = 34220 and f₃ = (0, 4/6, 5/6) enter **as numerals**. I recomputed them exactly (§5.4). |

### 5.2 Flags

**F1 (major; scope; this is why the verdict is FAIL).** The headline theorem C1 and the fiber
lemma C5 have **no Lean statement**. The hypotheses of the general lemmas carry all the
poset-level content:

- `common_interval_budget`'s `he`, `hl` are the miss-set bounds;
- `scaled_charge`'s `hk` is the hypergeometric/TV bound at q = 2B_t;
- `cap_closed`'s `hs` is the recurrence.

The README says this openly ("not fibers, measures, hypergeometric expectations or the
poset theorem"), so nothing is misrepresented. It does mean the Lean gives **no assurance**
about the poset-level mathematics.

**F2 (trivial given the hypotheses).**

- `common_interval_budget` is one `omega`.
- `scaled_charge` is `Nat.le_trans` of a multiplication monotonicity.
- The two examples are kernel `decide` on numerals.
- Only `bounded_increments` and `cap_closed` carry real, short inductive content.

**F3 (weakening relative to the README text).**

- `cap_closed` proves the growth bound only for an integer ratio.
- `bounded_increments` is generic telescoping and does not check the f-specific increment
  comparison.

Both gaps are one-line written facts, and I checked them (§5.3, §5.4).

**F4 (minor README drift; non-blocking; not edited).** The README names Lean 4.34.1; the
repository pin is 4.35.0. Both builds pass with identical output.

**Non-vacuity: PASS.** Every theorem has satisfiable hypotheses, and no hypothesis is
contradictory:

- `common_interval_budget`: (early, late, cap, k) = (1, 1, 1, 3).
- `bounded_increments`: f(j) = jL with equality, or F(j) = h! − (h−j)!.
- `scaled_charge`: (q, cap, a, d, k, p) = (4, 2, 2, 10, 80, 1). This is exactly the
  B₀ → B₁ step for h = 3, ε = 1/10, with equality 80 ≤ 80.
- `cap_closed`: u = (2, 79, 3159, 126359, …), u₀ = 2, c = 40, with equality in `hs`.
- The examples are closed true statements.

### 5.3 The written proof (outside the Lean bar; checked first-hand)

I re-derived every step of the README's argument. It is written out in full in the paper as
Lemmas 2.2 and 3.1–3.4, Proposition 3.5, Lemma 4.1, Theorem 4.2 and Corollary 4.3. **I found
no gap.** Points checked:

- **No outsider is both lower and upper**, by transitivity plus the antichain property.
- **Witness bounds.** A mark strictly before R misses the predecessor witness z_R, so
  \|E\| ≤ r; dually \|L\| ≤ s. Since \|M(z_R)\| + \|M(z_{S+1})\| ≤ r+s < k, some mark sits
  between the two witnesses, so R ≤ S (equality allowed). Every mark's admissible slot
  interval contains [R, S].
- **Relabeling.** Permuting central labels in place is a bijection of the fiber (σ, E, L),
  so the central order is uniform. The order of H in a fiber is therefore uniform on
  (h−j)! orders, and its TV is f(j) = 1 − (h−j)!/h!.
- **Averaging.** Convexity of TV over fibers, padding X to size q, and monotonicity of f
  give a mean over **fixed** H (not adapted to the extension) of at most E f(J), with
  J ~ Hypergeom(k, q, h).
- **Increments.** f(j+1) − f(j) = (h−j−1)(h−j−1)!/h! ≤ (h−1)/h, because n·n! is
  nondecreasing. Hence E f(J) ≤ (h−1)q/k.
- **Restriction.** Restricting to A_z = M(z) makes z neutral, keeps dropped marks neutral
  (antichain), loses no non-neutral vertex, and leaves TV unchanged (same P). So the budget
  drops by one and the ε-free property persists.
- **Side conditions.** These need B_t ≥ 1 (true: B_{t+1} ≥ 2B_t), h ≥ 2 and ε < 1. Then
  K = ⌈2(h−1)B_t/ε⌉ gives K > 2B_t and K ≥ h. This is where ε < 1 is used.
- **Base case.** For t = 0, every permutation of A is an automorphism of P, so TV = 0 and
  B₀ = h−1, which is attained.

**Dependencies.** The README credits the interval conditioning to #338 and the restriction to
#340. Both are now merged. The #341 argument re-derives what it uses; it does not invoke
their statements, so their own written status does not propagate here.

**Reviews.** The dossier's crediting of collaborators, and its statement that an independent
review is still owed, are recorded as is. My check is not that review.

### 5.4 Independent cross-checks (supplementary; not a substitute for Lean)

Scripts are in scratch, SHA-256 in `$B/scripts.sha256`:

- `arith_check.py`: `655ee42f…`
- `poset_sanity.py`: `47dd56db…`

**Exact arithmetic.** `python3 -I $B/arith_check.py` exits **0** and prints `ALL CHECKS PASS`.
It checks:

- B_t for h=3, ε=1/10: [2, 79, 3159, 126359], with sizes [3, 80, 3160, 126360] and c = 40;
- for h=2, ε=1/6: c = 12 and B = [1, 11, 131, 1571, 18851];
- B_t ≤ (h−1)c^t, B_t ≥ 1, K = B_{t+1}+1 ≥ h, K > 2B_t and (h−1)·2B_t/K ≤ ε on 38,220
  (h, ε, t) cases (h ≤ 8, ε = p/q with q ≤ 40, t ≤ 6);
- the f increment formula and bound, f(j) ≤ j(h−1)/h, and the ℕ-scaled form used by
  `bounded_increments`, for h ≤ 40;
- the HG(60,2,3) weights 30856/3306/58 from binomials and E f(J) = 233/3540 exactly;
- E f(J) ≤ (h−1)q/k on 18,904 (k, q, h) cases;
- the literal Lean numerals.

**Randomized exact search on small posets.** `python3 -I $B/poset_sanity.py 240 341` exits
**0**, with seed 341 over 240 s.

- **Scale.** 8,811 random posets (4–9 elements, antichains of 2–6 marks) and **every** one of
  their 13,953,327 linear extensions, with exact `Fraction`s.
- **Checks, with 0 failures:**
  - Lemma 3.1(a)(b) on every extension;
  - central-order uniformity in all 1,663,252 fibers (σ, E, L);
  - TV(H) ≤ E_Λ f(\|H∩X(Λ)\|) for 67,168 pairs and triples;
  - mean_H TV ≤ E f(J), for the antichain (8,978 cases) and for 95,796 sub-antichains;
  - the headline theorem in 56,007 (sub-antichain, h, ε) instances, 1,227 of them with
    t ≥ 1, for ε ∈ {2/5, 3/10, 1/6} (h=2) and {1/2, 7/10, 1/10} (h=3);
  - exact uniformity in all 18,260 t = 0 cases.
- **Largest observed ratio** of mean_H TV to E f(J): 7/9.
- **Mutation controls.** Each falsified check **failed** (exit 1), as it should:
  - `L1`: the bound in (a) lowered by one;
  - `L3`: fibers keyed by σ alone;
  - `T`: a false t-independent cap B_t := h−1.

  A first version of `T` (ε/4) did not trip on such small posets. It was replaced before
  the main run.
- **Limits.** The caps grow fast, so the t ≥ 1 headline instances are weak evidence. The
  lemma-level checks are the informative part.

### 5.5 Prior art and citations (checked)

These are read-only fetches from the arXiv API and the arXiv HTML page.

- **arXiv:2609.30895** is Max Aires, "Proof of the Kahn Saks Conjecture" (2026-09-25).
  - **Corollary 5:** for k ≥ 2 and ε > 0 there is η′ such that every antichain A with
    \|A\| = ω(n^{2/3−η′}) has δ_k(A;P) ≥ 1/k! − ε.
  - **Question 1 ("Width and tuple balance"):** does w(P) = ω(n^{2/3−η}) imply δ₃(P) → 1/6?
  - The README's description, "tuple balance in terms of marked width versus total order",
    is accurate.
- **arXiv:2510.26134** is Max Aires and Jeff Kahn, "Variance vs. range for linear extensions,
  and balancing extensions in posets of bounded width" (2025-10-30). It covers pair balance
  from a large incomparability count π(x). This is accurate.
  - It is a **different** Aires–Kahn paper from the arXiv:2509.11549 that #340 cites. Both
    exist; there is no mis-citation.
- I did not establish novelty or priority. The README claims neither.

---

## 6. Paper PDF (task 6)

**Path:** `research/reports/2026-12-08-local-miss-tuples/paper.pdf`

| Property | Value |
|---|---|
| Pages | **9** (US letter, 612 × 792 pt) |
| File size | **112,832 bytes** |
| SHA-256 | **`32bd4b275872f5707fadaa32b3df7bb7f11c3872be68cc4e73b78bafaee82e09`** |
| Source | `paper.tex`, 32,484 bytes, 100% ASCII (`grep -cP '[^\x00-\x7F]'` = 0), SHA-256 `0518f18b7f2b84e9c3c4f5aad6ae54a260d1b0dd3a044645ccbd1dc8a96e787c`. Compiled directly from the dossier copy. |
| Metadata | Title "Quantitative tuple balance under local varying-miss budgets"; Author "Derek Blair"; Producer xdvipdfmx; PDF 1.5. All 22 fonts embedded (`pdffonts`). |

### 6.1 TeX route

- **No TeX engine is on `PATH`.** `pdflatex`, `xelatex`, `lualatex`, `latexmk`, `kpsewhich`
  and TeX Live are not installed.
- **The Tectonic path VERIFY-340 used is gone.** That path is
  `/usr/lib/chatgpt/resources/tectonic/tectonic`. At 2026-12-09 16:36 its directory was
  replaced by Python helper scripts (`compiler/detect_tectonic.py` and others), and no
  binary remains there.
- **I found another existing Tectonic 0.17.0 (XeTeX).** It is a statically linked ELF at
  `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`,
  SHA-256 `a98aa59ad5c1df39a6c9e56cbfc5088f2b11d6c179c0130b97998e4bd46a46da`.
- **Nothing was installed or downloaded.** `--only-cached` used only the existing
  `~/.cache/tectonic` bundle subset. A listing of that cache (paths, sizes, mtimes) hashed
  identically before and after: `2bad32d0…`.
- **Output went to scratch.** The build wrote into `$B/tex`; only `paper.pdf` was copied into
  the dossier, so no aux or log files land there.

```sh
cd research/reports/2026-12-08-local-miss-tuples && \
  /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
  --only-cached --keep-logs --outdir $B/tex paper.tex
cp $B/tex/paper.pdf paper.pdf    # cmp: identical
```

**Final run: exit 0.** The TeX log has:

- 0 overfull and 0 underfull boxes;
- 0 missing characters;
- 0 undefined or multiply defined references;
- 0 LaTeX, font or package warnings.

**Fixes made while drafting and between the three compiles:**

- before the first compile:
  - a `\text{…}` display too long for one line, now a quote;
  - an uncited bibliography item (Lean 4, now cited);
- after the first compile:
  - an 18 pt overfull line (the inline source hash, now displayed on its own line);
  - underfull bibliography lines (now `\raggedright`);
- after the second compile:
  - sentence spacing in the axiom listing (now `\frenchspacing`), so that it matches the Lean
    output byte for byte.

**Render checks, each exit 0:**

- `pdfinfo`;
- `pdffonts`;
- `pdftotext -layout` (4,980 words);
- `pdftoppm -r 100 -png` (9 pages);
- `gs -q -dNOPAUSE -dBATCH -sDEVICE=nullpage`.

I inspected all 9 final pages by eye: no clipping, overlap, missing glyphs or blank pages.
The paper's axiom listing, extracted with `pdftotext` (page-break form feed stripped), is
**byte-identical** (`cmp`) to the Lean build output in §2.3. `--trust=0` prints with two
hyphens, not an en dash.

### 6.2 Contents

- Title, author "Derek Blair", date "Draft preprint, 9 December 2026".
- **Abstract.** It states the exact theorem and ends with a **Scope** paragraph:
  - the main theorem and fiber lemma are written only, and **there is no Lean statement of
    either**;
  - the six Lean statements are listed by kind;
  - nothing poset-level is formalized;
  - the result is a sufficient condition only, not the 1/3–2/3 conjecture or Aires's
    Question 1, with no novelty or priority claim.
- **§1** Introduction: the 1/3–2/3 conjecture, Kahn–Saks, Aires and Aires–Kahn, and a Status
  paragraph.
- **§2** Definitions; Lemma 2.2 (lower/upper exclusive); TV(H); the caps B_t.
- **§3** The fixed-outside-order lemma.
  - Lemma 3.1: witnesses, \|E\| ≤ r, \|L\| ≤ s, R ≤ S, slot intervals.
  - Lemma 3.2: central exchangeability.
  - Lemma 3.3: the fiber law f_h(j).
  - Lemma 3.4: increments.
  - Proposition 3.5: hypergeometric averaging, fixed H.
  - Example 3.6: 233/3540.
- **§4** Lemma 4.1 (restriction), Theorem 4.2 (main, by induction), Corollary 4.3 (growth),
  Table 1 (h=3, ε=1/10) and Remark 4.4 (pairs: base 12 versus #340's base 6; no sharpness
  claim for t ≥ 1).
- **§5** Formal verification.
  - Table 2: all six Lean statements in math notation, with their role.
  - An explicit "what this does and does not establish" paragraph, ending with "there is no
    Lean statement of Theorem 4.2".
  - Source hash, both toolchains, build command and the full axiom output.
  - Constant scan, `leanchecker` (with `--fresh` and controls), `nanoda` with its control.
  - Supplementary computations, labelled as not part of the proof.
- **§6** Status and limitations.
  - The proof is written.
  - The dossier says an independent review is still owed; the verifier's re-derivation is
    explicitly "not a substitute for that review, or for a formalization".
  - #338 and #340 are merged.
  - Prior art as checked in §5.5; no priority claim.
  - A "Preparation" note (AI assistant).
- **References** (9). The three arXiv items carry metadata checked against the arXiv API:
  - Aires; Aires–Kahn;
  - Kahn–Saks, Kislitsyn, Fredman, Linial;
  - Lean 4;
  - #338 and #340, with merge state from `gh pr view`.

The proof outline follows the README's argument step by step, with details written out. The
only additions are explicit proofs of facts the README states in one line: slot intervals,
B_t ≥ 1, and where ε < 1 is used.

---

## 7. Files changed (task 8) and handoff

New and **uncommitted** (untracked) files in `research/reports/2026-12-08-local-miss-tuples/`:

1. `paper.tex`
2. `paper.pdf`
3. `VERIFY-341.md` (this file)

**Other untracked files.** `git status --porcelain` also shows `BRIEF.md` and
`launch-claude-lane.sh` at the worktree root. They were already untracked when this lane
started, and they are the orchestrator's lane files, not mine.

**Tracked files.** No tracked file was modified. `LocalMissTuple.lean` and `README.md` are
byte-identical to the PR head (§2.2). The worktree stays detached at `5d4c4075`.

**Actions not taken.**

- No branch switch, commit, push, PR creation, merge or comment.
- No installs or removals.
- No Mathlib use or rebuild; it is not imported.
- No writes to toolchains or to `~/.cache/tectonic` (cache listing unchanged).
- No deletion of the other session's scratch oleans (§2.2).
- No home-root files.

**Network use, all read-only:**

- `gh pr view` for #341, #338 and #340;
- one `git fetch --dry-run`, which updates no refs;
- the arXiv API (`export.arxiv.org`) and one arXiv HTML page (2609.30895v1), for the
  citation checks.

**Scratch evidence** is under `/tmp/claude-1000/s/157657560412/scratchpad/math-verify-341-3X4Ss1/`:

- `pin/` and `readme/`: the fresh oleans;
- `build-*.log`, `audit-pin.log`, `lc-*.log` and their `*.exit` files;
- `Audit.lean`;
- `export/`: `lmt.ndjson`, `nanoda*.json`, `nanoda-*.log`;
- `arith_check.py` and `poset_sanity.py`, with their logs and `mutant-*.log`;
- `refs/`: arXiv metadata;
- `tex/`: `paper.log`, the Tectonic output, page PNGs and the cache-listing hashes.

Scratch is volatile. This receipt embeds every result the verdict depends on.

**Disk** (`/`, the build volume):

- 223,029,125,120 bytes free before the builds;
- 550,705,496,064 bytes free at handoff. Space was freed by something else on the machine;
  this lane only added small files.
- The 100 GB floor was never approached.
