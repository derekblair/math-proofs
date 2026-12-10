# VERIFY-301: Erdős #902, no 20-flip repair of vertex-deleted Paley 67

Verification lane `math-verify-301` (nibbles), batch 13, 2026-12-09.

- **PR:** derekblair/math-proofs#301 (draft), branch `peter/erdos902-paley67-repair-20261204`
- **Head verified:** `99991fe2fd14526c7ba9a138f1bd3ef304dfb133` (`git ls-remote` on the branch returned this SHA)
- **Base:** `master`; `origin/master` was `c0fdf5bff1bda72e0f385f5db6f5f50fc9933191` at fetch time; merge base `4d1c100a70299b6366216f0eeb3a2157457daaf5`
- **Toolchain pin:** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`; binary reports `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`

## Verdict: FAIL headline (the bar is not met)

The bar is "Lean proof verified + paper PDF made". The PR's only Lean file, `lean/MathProofs/Erdos902/CoverBudget.lean`, is sound:

- It builds fresh at the repository pin with exit 0 and no warnings.
- It contains no `sorry`, `admit`, `native_decide` or `axiom`.
- All six theorems depend on `propext` and `Quot.sound` at most. `tab_checks` uses no axioms at all.
- It passes a `leanchecker` kernel replay, including a `--fresh` replay of its whole import closure.

However, it proves only **one arithmetic step** of the argument. Take any finite list of (cost, cover) pairs drawn from a literal 32-entry table of numbers. If the costs sum to at most 20, the covers sum to less than 330.

No Lean statement mentions tournaments, the Paley tournament, property S4, arc reversals or the 330 holes. The headline, that no set of at most 20 arc reversals makes vertex-deleted Paley 67 into an S4 tournament, is **not formalized**. It rests on two things outside Lean:

- external Python/C++ computations, which this lane replayed but did not formally verify;
- a prose reduction, which this lane read and checked but which is not machine-checked.

The PR does not hide this. `PROOF.md` says "It is not a Lean proof". `lean/docs/erdos-902-paley67-repair.md` says the table extraction, symmetry reduction and residual searches are "not established by Lean". So the PR does not overclaim; the gap is measured against this lane's bar.

- **Statement fidelity:** **FAIL headline** (§2). The Lean component is a faithful formalization of the knapsack step only.
- **Supplementary evidence (not Lean):**
  - The PR's exact replay reproduces both committed logs byte for byte.
  - An ASan/UBSan build of the residual search gives byte-identical output with no sanitizer report.
  - An independent recomputation, written by this lane and sharing no code with the PR, confirms: Paley 67 has S4; the deletion leaves exactly 330 holes, all inside A; the symmetry claims hold; the Lean tables equal the true per-centre profiles at gains 0–15; and the 15-gain knapsack maximum is 318.
- **Paper: made.** `preprints/erdos-902-paley67-repair/paper.pdf` has 8 pages and is built from `paper.tex` in the same folder; see §8. It states the headline only as Theorem 1.1, conditional on Computations C1–C3. The only formally verified content it claims is the Lean lemma (its Theorems 4.1 and 4.2).

## 1. Headline claims made by the PR (exact quotes)

1. PR title: "Erdős #902: no 20-flip repair of vertex-deleted Paley 67".
2. PR body, Scope: "A vertex deletion from Paley 67 cannot be repaired to have Schütte's S4 property with 20 or fewer arc reversals. This is a local result around one seed, not a determination of f(4) or an exclusion of all 66-vertex tournaments."
3. `preprints/erdos-902-paley67-repair/PROOF.md`: "For every vertex of the Paley tournament on 67 vertices, the induced tournament left by deleting that vertex has edge-flip distance at least **21** from any 66-vertex tournament with Schütte's property S4."
4. `CONTENTS.md`: "**[COMPUTED]** no repair by at most 20 arc reversals around this seed; the global order-66 question is open."
5. Lean component, as claimed in `PROOF.md` §"Lean-checked arithmetic component": "checks the numerical envelope for both truncated per-center tables and proves that total cost at most 20 cannot cover 330 holes under that envelope."
6. The same, as claimed in `lean/docs/erdos-902-paley67-repair.md`: "verifies the two numerical coverage tables against a common envelope, and proves that the envelope at total budget 20 cannot cover 330 obligations."

The headline (claims 1–4) is a statement about tournaments: every set F of at most 20 arc reversals in P₆₇ − v leaves a tournament without property S4. Claims 5–6 describe the Lean scope.

## 2. Statement fidelity

Elaborated statements, recorded from the audit driver (§5):

```text
PaleyRepair.no_cover330 : ∀ (L : List PaleyRepair.Entry),
  (∀ (x : PaleyRepair.Entry), x ∈ L → PaleyRepair.Envelope x) →
    PaleyRepair.totalCost L ≤ 20 → PaleyRepair.totalCover L < 330
PaleyRepair.no_cover330_from_table : ∀ (L : List PaleyRepair.Entry),
  (∀ (x : PaleyRepair.Entry), x ∈ L → x ∈ PaleyRepair.tab) →
    PaleyRepair.totalCost L ≤ 20 → PaleyRepair.totalCover L < 330
def PaleyRepair.Envelope : PaleyRepair.Entry → Prop :=
fun x => x.snd ≤ 14 * x.fst + 46 ∧ (x.fst ≤ 10 → x.snd ≤ 14 * x.fst)
def PaleyRepair.tableA : List Nat :=
[0, 12, 25, 37, 49, 61, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256]
def PaleyRepair.tableB : List Nat :=
[0, 11, 20, 30, 42, 55, 68, 84, 99, 116, 134, 156, 178, 202, 228, 256]
```

Here `Entry := Nat × Nat`. `tab` is `tableA` and `tableB`, each paired with its indices 0..15 (32 entries). `totalCost` and `totalCover` sum the first and second components.

| Ingredient of the headline argument | Lean statement | Status |
|---|---|---|
| Headline: every F with \|F\| ≤ 20 leaves P₆₇ − v without S4 | none | **not formalized** |
| P₆₇ has S4; the deletion has exactly 330 holes, all inside A = N⁺(r) | none | external computation (C++/Python) |
| Covering relaxation: holes ≤ Σ_v profile(g_v), with Σ_v g_v ≤ \|F\| | none | prose argument only |
| `tableA`/`tableB` are the true per-centre maxima of P₆₇ − r | none (the tables are literal data in Lean) | external computation (Python) |
| Symmetry: the 33 residue multipliers about r are automorphisms, transitive on A and on B | none | external computation and prose |
| Knapsack step: if every g_v ≤ 15 and Σ g_v ≤ 20, then coverage < 330 | `no_cover330_from_table` (via `no_cover330`, `tab_checks`, `envelope_of_table`) | **formalized, faithful** |
| The case "some centre gains ≥ 16" reduces to 19 seeds | none | prose argument only |
| All 19 residual searches close at budget 20 | none | external computation (C++) |

**Knapsack step.** The Lean statement is faithful and somewhat more general than needed. It allows any number of entries and any mix of A-rows and B-rows. In particular it covers every allocation of gains g_v ≤ 15 to the 33 + 33 centres. It therefore implies the Python check `trunc(15,20)` (`max(D) < 330`). The Lean proof's arithmetic gives totalCover ≤ 14·20 + 46·1 = 326. The sharper maximum 318 comes from Python and from this lane's independent recomputation; it is not Lean-checked.

**Classification: FAIL headline.** The Lean theorems are not a weaker form of the headline. They are one numerical lemma used inside a computer-assisted argument. The remaining steps listed above are external computation or prose.

## 3. Fresh build (repository pin, empty output directory)

The module imports only `Std`, which ships with the toolchain, so no Mathlib packages are involved. The worktree had no `lean/.lake`. The module was compiled directly with the pinned `lean` binary (`.olean` and `.ilean`) into a freshly created, empty output directory. The `MathProofs` `lean_lib` in `lean/lakefile.lean` declares no extra Lean options.

Command (cwd `lean/`; `TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0`; `$V/out` contained 0 files beforehand):

```sh
env LEAN_PATH="$TC/lib/lean" "$TC/bin/lean" -R . \
  -o "$V/out/MathProofs/Erdos902/CoverBudget.olean" \
  -i "$V/out/MathProofs/Erdos902/CoverBudget.ilean" \
  MathProofs/Erdos902/CoverBudget.lean
```

Source `sha256 96637fe0f532ea3c8a712bdecca5ce27d9207598af99eac8f77cdd6500783fa0`. Complete log, exit **0**. The only output is the file's own `#print axioms` lines; there are no warnings.

```text
'PaleyRepair.no_cover330' depends on axioms: [propext, Quot.sound]
'PaleyRepair.tab_checks' does not depend on any axioms
'PaleyRepair.no_cover330_from_table' depends on axioms: [propext, Quot.sound]

real	0m1.342s
user	0m0.489s
sys	0m0.341s
start=2026-12-10T07:31:30Z end=2026-12-10T07:31:31Z exit=0
```

A strict rebuild used `--trust=0 -DwarningAsError=true` into a second empty directory. It also exited **0** with the same three lines. The two `.olean` files are byte-identical (`cmp` exit 0; both `sha256 e04d1e1191ebaa912db0dd2f2b22641b0b2bb0159feaf0f4106e53fc5351157b`).

## 4. Source scan (forbidden constructs)

Changed Lean files: `git diff --name-only --diff-filter=AMR origin/master...HEAD -- '*.lean'` lists only `lean/MathProofs/Erdos902/CoverBudget.lean`. Recorded commands and exits (grep exit 1 = no match):

```text
$ grep -nwE sorry|admit|native_decide|sorryAx lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -niE sorry|admit|native lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -nE ^\s*((private|protected|noncomputable|unsafe|partial)\s+)*(axiom|opaque)\b lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -nE unsafe|implemented_by|extern|ofReduceBool|trustCompiler|decide\s*\+kernel|Lean\.Elab lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -n set_option lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
```

**Result:** zero `sorry`, `admit`, `native_decide` or `axiom`/`opaque` declarations, and no `set_option`. The single `decide` (`tab_checks`) is ordinary kernel `decide`.

## 5. Axiom audit (every theorem in the module)

The audit driver `Audit301.lean` is reproduced in Appendix A. It imports the freshly built olean (`LEAN_PATH=$TC/lib/lean:$V/out`). Exit **0**. Recorded output:

```text
'PaleyRepair.count_bound' depends on axioms: [propext, Quot.sound]
'PaleyRepair.cover_bound' depends on axioms: [propext, Quot.sound]
'PaleyRepair.no_cover330' depends on axioms: [propext, Quot.sound]
'PaleyRepair.tab_checks' does not depend on any axioms
'PaleyRepair.envelope_of_table' depends on axioms: [propext, Quot.sound]
'PaleyRepair.no_cover330_from_table' depends on axioms: [propext, Quot.sound]
```

All are within the standard set {`propext`, `Classical.choice`, `Quot.sound`}. The driver also evaluated `PaleyRepair.tab`: 32 entries, (0,0), (1,12), …, (15,256) from `tableA`, then (0,0), (1,11), …, (15,256) from `tableB`.

## 6. Independent kernel replay

`leanchecker` comes from the pinned toolchain. It ran under `systemd-run --user --scope -p MemoryMax=4G`:

| Run | Result |
|---|---|
| `leanchecker MathProofs.Erdos902.CoverBudget` | exit **0** (0.5 s) |
| Negative control `leanchecker MathProofs.Erdos902.NoSuchModule` | `uncaught exception: Could not find any oleans for: MathProofs.Erdos902.NoSuchModule`, exit 1 |
| `leanchecker --fresh MathProofs.Erdos902.CoverBudget` (re-checks every constant of `Init`, `Std` and the module from scratch) | exit **0** (1 m 9.9 s) |

## 7. External computation (supplementary; not Lean)

This section is evidence about the computer-assisted parts. None of it is formal verification.

1. **PR replay.** In `preprints/erdos-902-paley67-repair/`, `sh replay.sh` ran under a 2 GB memory cap and exited **0** in 4.4 s. All six `SHA256SUMS` entries returned `OK`. `cmp` matched `COVER-EXACT.log` and `STAR20-FAST.log` byte for byte. Final line: `Exact replay verified: 19 forced repair seeds closed at budget 20.`
2. **Sanitizer replay.** `g++ -std=c++20 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all forced_star_exact_fast.cc`, run as `20 550000`, exited 0 with 0 bytes of stderr. Its stdout is byte-identical to the committed `STAR20-FAST.log` (`cmp` exit 0), and has 19 seed lines ending `capped 0 witness 0`.
3. **Search statistics** (from that log): 19 seeds; 654,187 search nodes in total; at most 44,213 nodes per seed, against a 550,000 cap; one complete 4-set scan. Every seed's five-dominator lower bound is 4. The 17-reversal seed is therefore closed at its root (remaining budget 3).
4. **Independent recomputation.** This lane wrote its own script (Appendix B, `sha256 3b4d0ddf…bec0`), run with `python3 -I`, exit 0. It enumerates holes over all 720,720 4-sets of the 66 vertices, checks the multipliers arc by arc, and computes the profiles by brute force over all subsets. Recorded output:

   ```text
   {"paley67_S4": true, "holes_all_4sets_of_66": 330, "holes_all_inside_A": true, "A_size": 33, "B_size": 33, "multipliers_automorphisms_fix_r_preserve_A_B_holes": true, "multiplier_orbit_of_minA_is_A": true, "multiplier_orbit_of_minB_is_B": true, "centre_A": 0, "missing_wins_A": 16, "profile_A": [0, 12, 25, 37, 49, 61, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256, 290], "centre_B": 1, "missing_wins_B": 17, "profile_B": [0, 11, 20, 30, 42, 55, 68, 84, 99, 116, 134, 156, 178, 202, 228, 256, 290, 330], "lean_tableA_equals_profile_A_0_to_15": true, "lean_tableB_equals_profile_B_0_to_15": true, "knapsack_gain_le_15_budget_le_20_max": 318, "knapsack_by_total_budget": [0, 12, 25, 37, 50, 62, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256, 268, 281, 293, 306, 318]}
   ```

   So the literal tables in the Lean file are the correct inputs for the knapsack step. This lane did **not** reimplement the residual search; it only replayed it, read it, and ran it under sanitizers.
5. **Code reading.** This lane read `forced_star_exact_fast.cc` and `cover_bound_extended.py`. The branching is complete: every legal completion F′ ⊇ F, with \|F′\| ≤ 20, lies under some branch. Memoization records only fully refuted flip sets, and never when the run was capped. The 48-hole prioritization falls back to a full scan before declaring success. The five-dominator cut is sound: in an S4 tournament every triple has at least five common dominators, and distinct new dominators need disjoint reversals. No defect was found. This is a reading, not a proof.

## 8. Paper

### Location (mirror rule)

The paper is filed at **`preprints/erdos-902-paley67-repair/paper.tex`** and **`preprints/erdos-902-paley67-repair/paper.pdf`**. It is not in the worktree root. This follows the existing `preprints/<slug>/paper.tex` + `paper.pdf` layout (for example `preprints/a186424/`, `preprints/c042-a191579/` and `preprints/c064-a115861/`).

The PR's own folder already holds a Markdown manuscript, `PROOF.md`, but no paper. The new `paper.tex` completes that manuscript into a typeset preprint rather than duplicating it. `PROOF.md` itself is untouched, because `SHA256SUMS` pins it and `replay.sh` checks it. No new top-level structure was created, and `CONTENTS.md` was not edited: the PR's own catalogue entry already links to the folder that now contains the paper.

### What the paper claims

- **Title:** *A Computer-Assisted Twenty-Reversal Obstruction for Vertex-Deleted Paley 67, with a Kernel-Checked Coverage-Budget Lemma*.
- **Theorem 1.1 (conditional):** the headline, stated only under the explicit hypothesis that Computations C1–C3 are correct. C1 is S4 of P₆₇ and the 330 holes; C2 is the profiles; C3 is the 19 residual searches.
- **Theorems 4.1 and 4.2:** the Lean statements `no_cover330_from_table` and `no_cover330`. The paper says they concern the literal numbers, and that identifying those numbers with the true profiles is Computation C2, outside Lean.
- **Status tables:** Table 3 and §9 ("Scope") say that the formally verified content is exactly Theorems 4.1 and 4.2. They also say what is not claimed: no general order-66 exclusion, no bound on f(4), no larger radius, no priority.
- **Proof outline:** the covering relaxation, symmetry, the 19 seeds, the five-dominator triple cut, branching completeness and memoization soundness. The paper gives human-checked proofs of these.

### Build

| Item | Value |
|---|---|
| Engine | Tectonic 0.17.0 at `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`, as used by the sibling lanes |
| Mode | offline (`--only-cached`, existing cache `~/.cache/tectonic`); nothing installed or downloaded |
| Source | pure ASCII (`grep -nP '[^\x00-\x7F]'` exit 1); packages limited to those already cached |

Command, run from the worktree root, **exit 0**:

```sh
SOURCE_DATE_EPOCH=1796774400 \
  /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
  --only-cached --untrusted preprints/erdos-902-paley67-repair/paper.tex
```

```text
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `preprints/erdos-902-paley67-repair/paper.pdf` (100.982421875 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
```

- **Only output:** the folder listing before and after the build differs by `> paper.pdf` alone.
- **TeX log:** a diagnostic build in the scratchpad used `--keep-logs`. `grep -nE 'Warning|Overfull|Underfull|Missing character|undefined|multiply' paper.log` exited 1: no warnings, no overfull or underfull boxes, no missing characters, no undefined references.
- **Reproducible:** the official PDF and the diagnostic PDF are byte-identical (`cmp` exit 0).
- **SHA-256:**
  - `paper.tex` `a95780ea8153fbfd73063cace39515c051512128b4a771980d1e26a8b0dfd01a`
  - `paper.pdf` `56820d6dcc7efb52cc1252e7e6b47c9dcf54c1b4d318dd91f9c9a1366d679761`
- **`pdfinfo`:** Title "A Computer-Assisted Twenty-Reversal Obstruction for Vertex-Deleted Paley 67", Author "Derek Blair", Creator "LaTeX with hyperref", Producer "xdvipdfmx (0.1)", Pages 8, Encrypted no, Page size 612 x 792 pts (letter), File size 103406 bytes, PDF version 1.5.
- **`pdffonts`:** 22 fonts, all embedded and subset (Latin Modern and MSBM10, Type 1C).

### Visual check

All 8 pages of the committed PDF were rendered with `pdftoppm` (100–110 dpi) and inspected one by one. Text, mathematics, the three tables, the typewriter Lean and command blocks, and the references all render. There are no missing glyphs, clipping, overlaps or blank pages. `pdftotext` shows no `??` (unresolved references). Its only `?` is the question in the introduction.

Earlier drafts had several defects, all fixed before the final build:

- three overfull boxes (long tuples, paths and a command);
- `--` collapsing to one dash in typewriter;
- lost code indentation;
- curly quotes in the axiom lines.

### Replay unaffected

After `paper.tex` and `paper.pdf` were added, `sh replay.sh` was rerun in the preprint folder. It exited 0 with the same seven lines, ending `Exact replay verified: 19 forced repair seeds closed at budget 20.`

## 9. Discrepancies and observations

1. **Toolchain.** `PROOF.md` and `lean/docs/erdos-902-paley67-repair.md` cite a "local Lean 4.34.1" audit (`LEAN-COVER.log`). The repository pin is v4.35.0. This lane's v4.35.0 build prints the same three axiom lines that `LEAN-COVER.log` records.
2. **CI does not build this module.** Actions run 47412817268 (pull_request, head `99991fe`) passed with `Build completed successfully (18284 jobs).` Its log has 0 occurrences of `CoverBudget`. The default target is `lean_exe mathproofs`, rooted at `Main` → `import Mathproofs`, and nothing imports the module. The green check is therefore no evidence for this file. The lakefile's `lean_lib MathProofs` has ``globs := #[.submodules `MathProofs]``, so an explicit `lake build MathProofs` should cover it; this lane did not run that command.
3. **Stale PR body.** The PR body's "Not verified: No Lean formalization" predates commit `99991fe`, which added the arithmetic Lean lemma. It remains true of the headline.
4. **Layout.** The module lives in the legacy `MathProofs` library (`lean/MathProofs/Erdos902/`; the lakefile comment says "Post-scope Seam B / Seam C libraries preserved"). The main `lean/Mathproofs/<Area>/` tree is not used. This does not break the build; it is noted for the catalogue.
5. `cover_bound_extended.py` enumerates holes only among 4-subsets of A, which relies on Paley 67 having S4. The C++ program, and this lane's script, count the 330 holes over all 4-sets of the 66 vertices instead. The second JSON line of `COVER-EXACT.log` (`truncated_budget_upper_coverage_0_to_19`, `forced_center`, `required_targets`) is not used by the final argument.

## 10. What would close the headline gap

A Lean proof would need the following. This lane attempted none of it.

- Definitions of tournaments on `Fin 66`/`Fin 67`, of property S4, of the Paley tournament and of arc-reversal sets.
- Kernel-checkable certificates, without `native_decide`, for:
  - S4 of P₆₇ and the 330 holes;
  - the two profile tables;
  - the 19 residual refutations (654,187 nodes).
- Formal proofs of the covering relaxation, the symmetry reduction and the five-dominator lemma.

## 11. Files

- **PR files (12, all read):** `CONTENTS.md` (M), `lean/MathProofs/Erdos902/CoverBudget.lean` (A), `lean/docs/erdos-902-paley67-repair.md` (A), and in `preprints/erdos-902-paley67-repair/`: `COVER-EXACT.log`, `LEAN-COVER.log`, `PROOF.md`, `ROOT-COLD.log`, `SHA256SUMS`, `STAR20-FAST.log`, `cover_bound_extended.py`, `forced_star_exact_fast.cc`, `replay.sh` (all A).
- **Added by this lane:** `VERIFY-301.md` (worktree root, per the brief), `preprints/erdos-902-paley67-repair/paper.tex` and `preprints/erdos-902-paley67-repair/paper.pdf` (per the mirror rule; see §8).
- **Proof sources:** unchanged. No Lean, Python, C++, log, checksum or catalogue file was edited. `PROOF.md` is left byte-identical because `SHA256SUMS` pins it and `replay.sh` checks it.
- Scratch logs from this run are not committed. Their recorded output is quoted above.

## Appendix A: `Audit301.lean` (sha256 `91eea49a37d138f3c558a1432af20f11277c60991f331387d5571fdc7313f26d`)

```lean
import MathProofs.Erdos902.CoverBudget
set_option pp.proofs false
-- Elaborated statements of every theorem in the module
#check @PaleyRepair.count_bound
#check @PaleyRepair.cover_bound
#check @PaleyRepair.no_cover330
#check @PaleyRepair.tab_checks
#check @PaleyRepair.envelope_of_table
#check @PaleyRepair.no_cover330_from_table
-- Definitions the statements depend on
#print PaleyRepair.Envelope
#print PaleyRepair.tableA
#print PaleyRepair.tableB
#print PaleyRepair.indexed
#print PaleyRepair.tab
#eval PaleyRepair.tab
#eval PaleyRepair.tab.length
-- Axiom audit for every theorem in the module
#print axioms PaleyRepair.count_bound
#print axioms PaleyRepair.cover_bound
#print axioms PaleyRepair.no_cover330
#print axioms PaleyRepair.tab_checks
#print axioms PaleyRepair.envelope_of_table
#print axioms PaleyRepair.no_cover330_from_table
```

## Appendix B: independent recomputation script

<details><summary><code>independent_tables.py</code> (sha256 <code>3b4d0ddf4edb0a821737d86e7f73c22c2cb8a91e1541096a3412de6688edbec0</code>)</summary>

```python
# Independent recomputation (verify lane #301) of the finite inputs behind
# PaleyRepair.tab. It shares no code with cover_bound_extended.py: holes are
# enumerated over all 4-subsets of the 66 vertices, the multiplier symmetry is
# checked arc by arc, and the profiles are found by brute force over subsets.
import itertools, json

p, r = 67, 66
QR = {(x * x) % p for x in range(1, p)}
assert len(QR) == 33 and (p - 1) not in QR          # -1 is a non-residue: a tournament

def beats(i, j):                                     # arc i -> j
    return (j - i) % p in QR

# dom[j] = bitmask of vertices beating j (vertices 0..66)
dom = [sum(1 << i for i in range(p) if i != j and beats(i, j)) for j in range(p)]

# (1) Paley 67 has property S4: every 4-set has a common dominator.
s4 = all(dom[a] & dom[b] & dom[c] & dom[d]
         for a, b, c, d in itertools.combinations(range(p), 4))

# (2) Delete r; holes = undominated 4-sets of the remaining 66-vertex tournament.
V = [v for v in range(p) if v != r]
keep = sum(1 << v for v in V)
dom66 = {j: dom[j] & keep for j in V}
holes = [q for q in itertools.combinations(V, 4)
         if not (dom66[q[0]] & dom66[q[1]] & dom66[q[2]] & dom66[q[3]])]
A = {v for v in V if beats(r, v)}                    # out-neighbours of r
B = set(V) - A
holes_in_A = all(set(q) <= A for q in holes)

# (3) Multipliers y -> r + s(y - r), s in QR: arc-preserving maps fixing r,
#     preserving A, B and the hole set, transitive on A and on B.
def mult(s):
    return {y: (r + s * (y - r)) % p for y in range(p)}
hole_set = set(holes)
sym_ok = True
for s in QR:
    f = mult(s)
    sym_ok &= f[r] == r
    sym_ok &= all(beats(f[i], f[j]) == beats(i, j) for i in range(p) for j in range(p) if i != j)
    sym_ok &= {f[v] for v in A} == A and {f[v] for v in B} == B
    sym_ok &= {tuple(sorted(f[x] for x in q)) for q in holes} == hole_set
orbit_A = {mult(s)[min(A)] for s in QR}
orbit_B = {mult(s)[min(B)] for s in QR}

# (4) Profile of a centre v: prof[k] = max over k-sets S of v's missing wins
#     into A of #{holes q : v not in q, every member of q not beaten by v lies in S}.
def profile(v):
    L = sorted(a for a in A if a != v and beats(a, v))
    pos = {a: i for i, a in enumerate(L)}
    masks = []
    for q in holes:
        if v in q:
            continue
        m = sum(1 << pos[a] for a in q if beats(a, v))
        assert m != 0                                # v does not dominate a hole
        masks.append(m)
    prof = [0] * (len(L) + 1)
    for S in range(1 << len(L)):                     # brute force over all subsets
        c = sum(1 for m in masks if m & ~S == 0)
        k = bin(S).count("1")
        if c > prof[k]:
            prof[k] = c
    return L, prof

LA, profA = profile(min(A))
LB, profB = profile(min(B))

# (5) Knapsack over all 66 centres, each gaining at most 15, total gains <= 20.
def knap(cap_gain, budget):
    best = [0] + [-1] * budget
    for prof in [profA] * 33 + [profB] * 33:
        nxt = [-1] * (budget + 1)
        for used, val in enumerate(best):
            if val < 0:
                continue
            for g in range(min(cap_gain, len(prof) - 1) + 1):
                if used + g <= budget:
                    nxt[used + g] = max(nxt[used + g], val + prof[g])
        best = nxt
    return best

D15 = knap(15, 20)
leanA = [0, 12, 25, 37, 49, 61, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256]
leanB = [0, 11, 20, 30, 42, 55, 68, 84, 99, 116, 134, 156, 178, 202, 228, 256]
print(json.dumps({
    "paley67_S4": s4,
    "holes_all_4sets_of_66": len(holes),
    "holes_all_inside_A": holes_in_A,
    "A_size": len(A), "B_size": len(B),
    "multipliers_automorphisms_fix_r_preserve_A_B_holes": bool(sym_ok),
    "multiplier_orbit_of_minA_is_A": orbit_A == A,
    "multiplier_orbit_of_minB_is_B": orbit_B == B,
    "centre_A": min(A), "missing_wins_A": len(LA), "profile_A": profA,
    "centre_B": min(B), "missing_wins_B": len(LB), "profile_B": profB,
    "lean_tableA_equals_profile_A_0_to_15": profA[:16] == leanA,
    "lean_tableB_equals_profile_B_0_to_15": profB[:16] == leanB,
    "knapsack_gain_le_15_budget_le_20_max": max(D15),
    "knapsack_by_total_budget": D15,
}))
```

</details>
