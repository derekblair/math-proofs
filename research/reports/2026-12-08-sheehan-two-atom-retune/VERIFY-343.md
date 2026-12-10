# Verification of math-proofs PR #343

**Verdict: PASS at the merge bar (Lean proof verified + paper PDF made).**

This supersedes the FAIL recorded at commit `3c2c69bf3`, when the PR contained no Lean. The successor lane (math-formalize-343) formalized the headline theorem in this dossier.

- **Lean.** Theorem 1 of the paper is `TwoAtom.two_atom_barrier` in `TwoAtomBarrier.lean`.
  - A fresh build of the five modules into an empty directory exited 0, compiled with `--trust=0` and warnings as errors.
  - No `sorry`, `admit`, `native_decide` or `axiom` declaration occurs.
  - `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.
- **Scope of the formal result.** It is the full headline theorem, and slightly stronger: it holds for every real `p`, not only `p ∈ [0,1]`.
  - The proof uses only the lower bounds in Lemmas 2 and 3.
  - Their equality cases are not formalized: exhaustiveness of Table 1, and Λ₀(r) = 15α¹⁵.
- **PDF.** `paper.pdf` was rebuilt from the updated `paper.tex`. It is 11 pages and the log is clean.
- **Caveat on independence.** The lane that wrote the Lean also reviewed it.
  - The kernel check does not depend on the author.
  - Whether `TwoAtomDefs.lean` says what the paper says is this lane's own reading (below), backed by machine cross-checks of the graph.
  - The most useful remaining review is an independent read of `TwoAtomDefs.lean` (157 lines) against paper §§2–3.

## History

| Lane | Commit | Verdict | Reason |
| --- | --- | --- | --- |
| math-verify-343 | `3c2c69bf3` | FAIL | No Lean statement of the headline theorem existed. |
| math-formalize-343 | the commit carrying this revision | PASS | Headline formalized; fresh build exit 0; standard axioms only. |

## Identity and scope

- Date: 2026-12-09 America/Los_Angeles (2026-12-10 UTC).
- PR #343 (draft), head branch `brian/sheehan-two-atom-retune-20261208`.
  - This lane started from `3c2c69bf3ae2d9641d58feec7cfce59adca2753e`.
  - Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-343`, detached at that commit. There was no branch switch.
- Dossier: `research/reports/2026-12-08-sheehan-two-atom-retune/`.
- The author's computational inputs are unchanged:

```text
181784a1a0590240e12c05511f7a7657218fac844169b7186aa936c127ba0a56  two-atom-certificate.cjs
1dbbf1773489c7082aa3c2689de78711c954f94d0b099b998fb2f044990e1df3  zero-load-coefficients.json
```

- `README.md` only gained an appended addendum (12 added lines, no deletions). Its original text had SHA-256 `9563fa36f310bbc044f73cc6db7f5c5c814f0d45d48aabd9944499a57be5d281`.

## The theorem

**Paper, Theorem 1.** Let (G, C) be the 16-regular graph on 384 vertices with Hamilton cycle C defined in Section 3, the construction of #342. Let ρ ∈ V(C) be any root, let α, β be real with 0 < 2β ≤ α < 1, and let p ∈ [0, 1]. Then some atom E ∈ ℬ_ρ violates criterion (2.3) of Liu–Liu–Ning, that is, Pr_p(E)(μ(E) + Φ(E)) > μ(E).

**Lean** (`TwoAtomBarrier.lean`, namespace `TwoAtom`):

```lean
theorem two_atom_barrier (ρ : ℕ) (hρ : ρ < 384) (α β p : ℝ) (hβ : 0 < 2 * β)
    (hαβ : 2 * β ≤ α) (hα : α < 1) :
    ∃ E ∈ family ρ, weight α β E < prob p E * (weight α β E + Phi ρ α β E)

theorem not_criterion (ρ : ℕ) (hρ : ρ < 384) (α β p : ℝ) (hβ : 0 < 2 * β)
    (hαβ : 2 * β ≤ α) (hα : α < 1) : ¬ Criterion ρ α β p
```

How the Lean statement differs from the paper's:
- `p` ranges over all reals; the paper's `p ∈ [0,1]` is a special case.
- Vertices are natural numbers, and `ρ < 384` expresses ρ ∈ V(C).
- The hypotheses `0 < 2 * β`, `2 * β ≤ α` and `α < 1` are the paper's `0 < 2β ≤ α < 1`.

## Statement fidelity: `TwoAtomDefs.lean` against paper §§2–3

`TwoAtomDefs.lean` defines every object in the Lean statement. It imports only Mathlib and computes nothing.

| Lean | Definition (abridged) | Paper | Verdict |
| --- | --- | --- | --- |
| `V` | `range 384` | V(C) = {0,…,383} | match |
| `red x y` | `(x+1)%384 = y ∨ (y+1)%384 = x` | edges of C | match |
| `green x y` | `x, y < 384`, same 96-block, then `greenBB` / `greenAB` / `greenAA` on local labels | H, §3 items 1–3 | match; machine-checked below |
| `closedNbhd v` | `V.filter (u = v ∨ green v u)` | D_v = N_H[v] | match |
| `pathPos ρ x` | `(x + 383 − ρ) % 384` | position on P = C − ρ: ρ+1 ↦ 0, …, ρ−1 ↦ 382 | match (ρ itself ↦ 383) |
| `Bside ρ`, `Aside ρ` | `x ≠ ρ`, with even or odd position | the bipartition of P with both endpoints in B | match; lemma `mem_Bside` proves B = parity opposite ρ |
| `pathNbrs ρ a` | `V.filter (x ≠ ρ ∧ red a x)` | N_P(a) | match |
| `zeroSet ρ D` | `D ∩ Bside ρ` | Z_D | match |
| `constraints ρ D` | `(D ∩ Aside ρ).image (pathNbrs ρ)` | 𝓕_D = {N_P(a) : a ∈ D ∩ A} | match |
| `minTransversals ρ D` | `R ⊆ V`: a transversal of 𝓕_D, no proper subset is one, disjoint from Z_D | ℛ_D | match (note 1) |
| `family ρ` | union over `v` with `ρ ∉ D_v` of `{(Z_{D_v}, R) : R ∈ ℛ_{D_v}}`, a `Finset` of pairs | ℬ_ρ, the *distinct* specifications | match (note 2) |
| `weight`, `prob` | `α^|Z| β^|R|`, `(1−p)^|Z| p^|R|` | μ, Pr_p | match |
| `load0`, `load1` | sum of `weight` over `E ∈ family ρ` with `i ∈ Z_E` (resp. `i ∈ R_E`) | Λ₀, Λ₁ | match |
| `Phi` | `∏_{i∈Z}(1 + load1 i) · ∏_{i∈R}(1 + load0 i)` | Φ | match |
| `Criterion` | `∀ E ∈ family ρ, prob · (weight + Phi) ≤ weight` | (2.3) for every E ∈ ℬ_ρ | match |

Notes:
1. The Lean definition takes the minimal transversals of 𝓕_D that are disjoint from Z_D.
   - This is equivalent to taking the minimal elements among transversals disjoint from Z_D, because every subset of a set disjoint from Z_D is itself disjoint from Z_D.
   - `R` is not restricted to B in the definition, but minimality forces `R ⊆ ⋃𝓕_D ⊆ B`.
2. As a `Finset` of pairs, the family counts a specification once even when several closures produce it. The loads sum over this set, as in LLN.
3. The correspondence between paper §2 and LLN §§2–3 (arXiv:2611.06985v1) was checked in lane 1 and in VERIFY-342. This lane did not repeat it.

**Graph cross-checks:**
- **Kernel agreement with #342.** A scratch module, not committed, copied the definitions `side` … `green` verbatim from #342's `SharpLoadsFixture.lean`.
  - It proved by `decide +kernel` that for all x, y < 384, `TwoAtom.green x y = (x/96 == y/96 && Fixture342.green (x/96 % 2) (x % 96) (y % 96))`.
  - It exited 0 after 15.4 s, and `#print axioms` reports that it depends on no axioms.
  - The fixture file is identical at the pinned commit `7b82cdb1` and on `origin/master`: `git diff --stat` printed nothing.
- **Python.** A literal port of `green` has 2,688 undirected edges. Its graph equals each of three others:
  - a port of the #342 fixture;
  - lane 1's independent rebuild from the #342 prose;
  - the graph built by the dossier's own `two-atom-certificate.cjs`.
- **Lean sanity theorems** in `TwoAtomCert.lean`, not used by the proof:
  - `green_symm`, `green_irrefl` and `green_not_red`;
  - `green_degree`: every x < 384 has exactly 14 green neighbours.

## Proof structure

| File | Lines | SHA-256 | Role |
| --- | ---: | --- | --- |
| `TwoAtomDefs.lean` | 157 | `f153cb382b6a81844f2d70ee734aa7ac7e6b01fd0972e7fbe9717638ee406945` | Statement-level definitions (above). |
| `TwoAtomData.lean` | 44 (515,193 bytes) | `2d5d6a960f174bc899624a6f2ac43022aabb3289caec0d98e31a467a684fa055` | Untrusted data from `gen_data.py`: per block, the witness closures and the 2,388 / 2,462 / 2,388 / 2,462 minimal transversals that meet the zero coordinates of E⁰. |
| `TwoAtomAnalytic.lean` | 412 | `936cb7b8bcadd81008b160c6f212e48f2de98a5258b9f7790330efe86cae6ba6` | Table 1 rows, `P0`, the box test with `boxCheck_sound`, `box_odd` and `box_even` (`decide +kernel`), `key_high`, `key`. |
| `TwoAtomCert.lean` | 728 | `564901772578b0736b56a1866d2af55b17de2c29b9d975ecf00a586cfac78edc` | Bridge `mem_family_of_checkAtom`, `zeroCheck0..3` and `posCheck0..3` (`decide +kernel`), `zero_atom`, `pos_atom`, graph sanity checks. |
| `TwoAtomBarrier.lean` | 101 | `5b35ad62b11c2b8f5d02ea6b2b4999efb98ca15042168ed138806db014b3a3c4` | `two_atom_barrier`, `not_criterion`, `#print axioms`. |
| `gen_data.py` | 88 | `4856956db9403cb03cff63fb7b7ad08643727d59a713ca09c665d854293cad7c` | Generator for `TwoAtomData.lean`. |
| `build-lean.sh` | 29 | `fcb780455b66966fd3bfc9acdbececc60e088cff6a8acd26c6912602e9e93267` | Builds the modules in dependency order. |

The proof runs in four steps:
1. **`pos_atom`.** Take a block j ≠ ρ/96 with j ≡ ρ (mod 2). Then E⁺ = (∅, R⁺) ∈ ℬ_ρ, |R⁺| = 11, and Φ(E⁺) ≥ (1 + 15α¹⁵)¹¹.
   - For each r ∈ R⁺ the kernel certifies fifteen distinct filler atoms (N_H[u], ∅), u ∈ N_H[r]. Each lies in B and so avoids ρ.
   - Hence Λ₀(r) ≥ 15α¹⁵.
2. **`zero_atom`.** Take a block j ≠ ρ/96 with j ≢ ρ. Then E⁰ = (N_H[w], ∅) ∈ ℬ_ρ, |Z⁰| = 15, and Φ(E⁰) ≥ P₀⁽ᵗ⁾(α, β). The kernel checks five things:
   - each witness closure equals N_H[v] and lies in the block;
   - N_H[w] lies in B and in the block;
   - each listed R is a minimal transversal of 𝓕_D disjoint from Z_D;
   - the listed specifications strictly increase under an injective key, so they are distinct;
   - for each z ∈ Z⁰, the listed atoms with z ∈ R have exactly the shape counts of that row of Table 1.
3. **`key`.** For 0 < 2β ≤ α < 1, α¹⁵ < P₀⁽ᵗ⁾(α,β)(1 − β/(1+15α¹⁵))¹⁵. The box test covers α ≤ 15/16, and a convexity argument covers α > 15/16.
4. **`two_atom_barrier`.** Suppose (2.3) held for every atom, and put s = 1 + 15α¹⁵.
   - E⁺ gives p ≤ β/s, so 1 − p ≥ 1 − β/s > 0.
   - E⁰ gives (1−p)¹⁵ P₀ ≤ α¹⁵.
   - Together these contradict `key`.
   - Intact blocks of both parities exist for every ρ: each parity has two blocks, and ρ lies in only one block.

**The box test follows the dossier script.** It uses the same start rectangle, [0, 15/16] × [0, 1/2] on the grid 2⁻¹⁴ℤ, the same split rule, and the same strict corner test. A literal Python port of the Lean `boxCheck` reproduces the script's counts exactly:

| Parity | Rectangles visited | Proved | Empty | Max depth |
| --- | ---: | ---: | ---: | ---: |
| odd | 1,513 | 737 | 20 | 19 |
| even | 1,655 | 808 | 20 | 19 |

**`gen_data.py` is reproducible.** `python3 -I gen_data.py <out>` exited 0 in under 1 s, and its output equals the committed `TwoAtomData.lean` byte for byte (`cmp` exit 0).

## Lean build from clean state

- **Toolchain:** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. This is the repository pin in `lean/lean-toolchain`.
- **Mathlib:** `56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned in `lean/lakefile.lean` and `lean/lake-manifest.json`.
  - The oleans came from the existing cache `/home/derekblair/lean-cache/mathlib-56a00585/packages`.
  - Mathlib was not rebuilt, and no cache was modified.
- **No Lake project or CI change.** The `lean/` Lake project and its CI are untouched. As in the #335 and #342 dossiers, the Lean files stand alone, and `build-lean.sh` compiles them in dependency order with plain `lean`.

The final run used the committed script with a relative output path, started from an empty scratch directory:

```sh
cd /tmp/claude-1000/s/281831282359/scratchpad/v343/fresh2   # created empty
MATHLIB_PACKAGES=/home/derekblair/lean-cache/mathlib-56a00585/packages \
LEAN=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  /home/derekblair/projects/math/math-proofs/worktrees/math-verify-343/research/reports/2026-12-08-sheehan-two-atom-retune/build-lean.sh out
```

**Exit 0, wall time 188.5 s.** The oleans were written to `fresh2/out`; nothing was written into the dossier. Output, verbatim:

```text
== TwoAtomDefs
== TwoAtomData
== TwoAtomAnalytic
== TwoAtomCert
== TwoAtomBarrier
'TwoAtom.two_atom_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoAtom.not_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoAtom.green_symm' depends on axioms: [propext, Quot.sound]
'TwoAtom.green_irrefl' depends on axioms: [propext, Quot.sound]
'TwoAtom.green_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoAtom.green_not_red' depends on axioms: [propext, Quot.sound]
== all modules built into /tmp/claude-1000/s/281831282359/scratchpad/v343/fresh2/out
```

- **Earlier fresh run.** Before a fix to how the script resolves relative paths, a fresh run with an absolute output path exited 0 in 177.1 s, with the same output.
- **Per-module compile times** from the last incremental builds, warnings as errors:

| Module | Time |
| --- | ---: |
| Defs | 2.0 s |
| Data | 22.5 s |
| Analytic | 14.4 s |
| Cert | 136.0 s |
| Barrier | 3.0 s |

- **Olean sizes:**

| Module | Bytes |
| --- | ---: |
| Defs | 287,296 |
| Data | 49,100,064 |
| Analytic | 10,500,688 |
| Cert | 1,915,072 |
| Barrier | 1,419,136 |

## Forbidden-token scan

Run from the dossier directory:

```sh
grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|\bunsafe\b|@\[extern|ofReduceBool|Lean\.trustCompiler|set_option debug" TwoAtom*.lean
```

- Exit 1: no matches. The counts of `sorry`, `admit`, `native_decide` and `axiom` declarations are all 0.
- There are no build warnings: warnings are errors.
- **Kernel computations.** The twelve large ones are `decide +kernel` theorems:
  - `zeroCheck0`–`zeroCheck3` and `posCheck0`–`posCheck3`;
  - `box_odd` and `box_even`;
  - `redFreeCheck_ok` and `simpleRegularCheck_ok`.

  Five small facts use plain `decide`, whose proofs the kernel also checks.

## `#print axioms`

Full output of the build:

```text
'TwoAtom.two_atom_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoAtom.not_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoAtom.green_symm' depends on axioms: [propext, Quot.sound]
'TwoAtom.green_irrefl' depends on axioms: [propext, Quot.sound]
'TwoAtom.green_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoAtom.green_not_red' depends on axioms: [propext, Quot.sound]
```

## What is not formalized

- **The equality cases of Lemmas 2 and 3:** exhaustiveness of Table 1, and Λ₀(r) = 15α¹⁵.
  - These rest on the dossier's JS enumeration, lane 1's independent Python enumeration and the all-roots harness.
  - Theorem 1 does not need them.
- **The match between paper §2 and LLN §§2–3.** This is a reading of the source; no Lean formalization of LLN exists.
- **Facts of §3 that the proof does not use:** the second Hamilton cycle and the rotation automorphism.
  - 16-regularity of G = C ∪ H follows at once from the four sanity theorems, but it is not stated as a Lean theorem.
- **LLN Corollary 2.6,** which links (2.3) to the Moser–Tardos algorithm. Theorem 1 is about (2.3) itself.
- **Remark 6,** the floating-point margin. It is not part of the proof.

## Non-Lean verification (lane 1, still valid)

The author's computational files are unchanged, so lane 1's results stand. Its scratch scripts live in `/tmp/claude-1000/s/281831282359/scratchpad/v343/`; they are ephemeral and not part of the PR.

| Check | Exit | Result |
| --- | ---: | --- |
| `node two-atom-certificate.cjs` (Node.js v26.13.1) | 0 | odd `{"n":1513,"skip":20,"pass":737,"maxDepth":19,"fail":null}`, even `{"n":1655,"skip":20,"pass":808,"maxDepth":19,"fail":null}`, `high-alpha boundary checks PASS`, 1.46 s |
| `node harness.cjs` (dossier functions, unmodified) | 0 | The JSON snapshot equals recomputation for both parities. All 384 roots: 576 zero-atom and 576 positive-atom block checks, 0 problems. |
| `python3 -I independent.py` (no shared code, Berge's algorithm) | 0 | Roots 0 and 1: 12,042 and 12,630 atoms. Identical to the dossier's sets; snapshot rows equal; Λ₀(r) = 15α¹⁵. |
| `python3 -I structure.py` | 0 | The README's local claims: closures, path constraints, minimal cover R⁺, N_H[w], block locality. |
| `python3 -I graphprops.py` | 0 | 16-regular; 2,688 green edges; none between blocks; +192 automorphism; second Hamilton cycle. |
| `python3 -I boxes.py` (exact `Fraction`, quadrisection) | 0 | Odd: 1,161 proved, 43 empty. Even: 1,311 proved, 43 empty. Depth 10, 0 undecided. Boundary inequalities true. |

## Paper PDF

`paper.tex` changes in this lane:
- **Abstract:** the sentence "not formalized in Lean" now describes the formalization.
- **§1, "Verification status":** rewritten.
- **§7.1, "Lean verification":** rewritten. It now covers the files, the statement, Table 2 (Lean definitions against the paper), the proof outline, kernel computation, build and axioms, and the graph checks.
- **§7.4, "Trust base and what remains unformalized":** rewritten.
- **Reference [3]:** lists the Lean files.
- **Labels:** added for Remark 6, §7.2 and §7.3.

Theorem 1, the mathematics of §§2–6, and §8 (Scope) are unchanged.

**TeX engine.** As in lane 1, Tectonic 0.17.0 from the Codex runtime cache, run with `--only-cached`; nothing was downloaded or installed. The capability pointer `~/.local/bin/tectonic` is still a dangling symlink, so lane 1's coordinator note stands. This lane did not modify `~/capabilities`.

Compile command, run from `/tmp/claude-1000/s/281831282359/scratchpad/v343/tex2`:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/claude-1000/s/281831282359/scratchpad/v343/tex2 /home/derekblair/projects/math/math-proofs/worktrees/math-verify-343/research/reports/2026-12-08-sheehan-two-atom-retune/paper.tex
```

- The compile exited 0.
- Log scan `grep -nE '^LaTeX Warning:|^Package .* Warning:|^(Over|Under)full|Missing character:|^!' paper.log` exited 1 (no matches).
- Stderr also carried 90 Fontconfig lines. These come from the system font configuration and are not LaTeX diagnostics; lane 1 saw the same.
- The PDF was copied into the dossier with `cp -p`, and `cmp` confirms it is identical to the build output.

**PDF facts:**

| Property | Value |
| --- | --- |
| Pages | 11, US Letter (612 × 792 pt) |
| PDF version | 1.5 |
| Size | 120,686 bytes |
| PDF SHA-256 | `ac2bf599796a1ecb6dc6081b730ded6fcfa0bf632ca2872655f9f80af0c58aa4` |
| TeX SHA-256 | `40b37863101e4bc175a465f7f2360a29666497c2a5daab84655743be5fc33ee0` |

**Render check.** All 11 pages were rendered with `pdftoppm` and inspected. Title, abstract, tables, code blocks, references and page numbers are legible, with no overflow, clipping, missing glyphs or broken references.

## Disk floor

Free space on `/home` was 1,656,630,620,160 bytes after the first fresh Lean build and 1,657,062,035,456 bytes after the final one. That is far above the 100 GB stop floor.

## Files changed in this lane

| File (in the dossier) | Status |
| --- | --- |
| `TwoAtomDefs.lean` | New |
| `TwoAtomData.lean` | New |
| `TwoAtomAnalytic.lean` | New |
| `TwoAtomCert.lean` | New |
| `TwoAtomBarrier.lean` | New |
| `gen_data.py` | New |
| `build-lean.sh` | New |
| `paper.tex` | Modified |
| `paper.pdf` | Modified |
| `VERIFY-343.md` | Modified |
| `README.md` | Modified: appended addendum only |

Left alone:
- **Not committed:** `BRIEF.md` and `launch-claude-lane.sh` at the worktree root. They predate the lane.
- **Not touched:**
  - `two-atom-certificate.cjs` and `zero-load-coefficients.json`;
  - the `lean/` project;
  - `lean/formalization.yaml`, which catalogues preprints and the `lean/` project and lists no `research/reports` dossier;
  - `~/capabilities`.
- **PR:** no comment, no PR body edit, no merge. The PR stays a draft.
- **Scratch material:** only under `/tmp/claude-1000/s/281831282359/scratchpad/v343/`.
