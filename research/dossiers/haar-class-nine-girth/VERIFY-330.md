# VERIFY-330: verified proof and paper PDF

**Verdict: PASS at Derek's verified-proof + paper-PDF bar.**

The headline theorem has an exact Lean statement, `HaarClassNine.any_ports`. All four dossier modules build fresh from an empty output directory under the repository pin, Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; every exit code is 0. The source scans find zero `sorry`, `admit`, `native_decide` or `axiom`. All 20 public theorems use only `propext`, `Classical.choice` and `Quot.sound`. A kernel replay of the modules' oleans with `leanchecker` passes on both pins. A from-scratch replay of the headline module's entire import closure also passes. The statement says what the prose says: a separate audit file proves that the hypothesis equals Mathlib's "nilpotent of class at most 9" and that the conclusion implies Mathlib's `SimpleGraph.egirth ≤ 72`. `paper.pdf` was compiled offline, all 5 pages were rendered and inspected, and the TeX log is clean.

**One explicit qualification, not waived silently.** `verify.sh` passes the strict flag `-DwarningAsError=true`. Under the repository pin, that flag turns four unused-tactic **style** warnings into errors: `HaarClassNineClosure.lean:64:60`, `:68:60`, `:72:56` and `HaarClassNineGraph.lean:88:45`. Under strict mode on 4.35.0, those two modules therefore exit 1, and the modules that import them fail as a consequence. These warnings are not proof holes, and no linter was disabled or source edited. The strict, warning-free build passes completely under the dossier's documented pin, Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. So this PASS does not certify a warning-free strict build on 4.35.0. The same pattern was recorded for PR #321.

- Date: December 9, 2026. Owner: Derek Blair. Brief: `BRIEF.md` in the worktree root.
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-330`, detached at the PR head.
- Verified HEAD: `68195ddd04109b92bfe39aadd19da143911f2eca`. It equals PR #330's `headRefOid` on GitHub. The PR is a draft with base `master`; its merge-base with `origin/master` is `c8cec2d7c635`.
- PR scope: 16 added files, all in `research/dossiers/haar-class-nine-girth/`, including 4 `.lean` files.
- No branch switch, commit, push, PR action or comment was made.

## 1. Exact theorem and scope

**Informal claim** (`README.md:3–6`): any three distinct ports in any group of nilpotency class at most nine give a simple even cycle of length at most 72. The PR title says "class-nine", but the claim covers class *at most* nine.

**Lean headline** (`HaarClassNine.lean:20`), as elaborated by `#print` on both pins:

```lean
theorem HaarClassNine.any_ports.{u_1} : ∀ {G : Type u_1} [inst : Group G],
  HaarClassNineClosure.L G 9 = ⊥ →
    ∀ (r s t : G), r ≠ s → r ≠ t → s ≠ t → ∃ k, 4 ≤ k ∧ k ≤ 72 ∧ Even k ∧ HaarClassNineGraph.HasPortCycle r s t k
```

with these definitions:

```lean
@[reducible] def HaarClassNineClosure.L.{u_2} : (G : Type u_2) → [inst : Group G] → ℕ → Subgroup G :=
fun G [Group G] i => ⊤.lowerCentralSeries i
def HaarClassNineGraph.HasPortCycle.{u_1} : {G : Type u_1} → [Group G] → G → G → G → ℕ → Prop :=
fun {G} [Group G] r s t k =>
  ∃ w, Function.Injective w ∧ ∀ (i : Fin k), HaarClassNineGraph.adj r s t (w i) (w ⟨(↑i + 1) % k, ⋯⟩)
def HaarClassNineGraph.adj.{u_1} : {G : Type u_1} → [Group G] → G → G → G → Bool × G → Bool × G → Prop :=
fun {G} [Group G] r s t a b =>
  if a.1 = true then b.1 = false ∧ (a.2 = b.2 * r ∨ a.2 = b.2 * s ∨ a.2 = b.2 * t)
  else b.1 = true ∧ (b.2 = a.2 * r ∨ b.2 = a.2 * s ∨ b.2 = a.2 * t)
```

What these mean:

- `L G i` is Mathlib's lower central series of `⊤`, so `L G 0 = G` and `L G 9 = γ₁₀(G)`.
- `adj r s t` is the Haar graph `H(G;{r,s,t})` on `Bool × G`. It joins `(false,g)` to `(true,g·x)` for `x ∈ {r,s,t}` and has no edges inside a layer.
- `HasPortCycle` gives an injective `Fin k → Bool × G` with every cyclically consecutive pair adjacent. Since 4 ≤ k, this is a genuine simple cycle of length k.

There is no finiteness, generation, connectivity, order or exponent hypothesis. `HaarClassNineGraph.any_ports` is the generic graph module's version, and it assumes closure of the word `W` as a premise. The headline theorem discharges that premise with `HaarClassNineClosure.closes`, so no premise is left open.

**What is in Lean and what is not:**

| Claim in the dossier | Status |
| --- | --- |
| Universal ordinary girth ≤ 72 for class ≤ 9 and three distinct ports (`README.md:3–6`, `LEAN.md:3–7`) | **Lean, verified here** |
| P, Q have first nonzero Magnus degree 5; W has first nonzero degree exactly 10 (`README.md:22–40`) | Python computation only; `replay9.py` re-run, PASS (§8). The Lean proof does not use Magnus. |
| C++ search counts 1,092/132 at depth 24 and 3,354/264 at depth 26; Nielsen probe | Finite probes only; reproduced (§8). They exclude nothing outside their families. |
| Finite attainment: the extremal girth over finite class-≤c groups equals the free-nilpotent girth (`README.md:42–63`) | Written only; not re-derived or formalized here |
| Finite witness of size ≤ 2p^{c(c+1)/2} (`FINITE-QUOTIENT.md`) and the field-threshold remark (`LEAN.md:32–37`) | Written only; `generic_matrix_replay.py` re-run, PASS (random instances only) |
| Sharpness of 72, dyadic or power-of-two cycles, priority, Erdős–Gyárfás | **Not claimed** by the dossier, and not claimed here |

The headline is formalized, so there is no headline-bar failure.

## 2. Statement fidelity

How each Lean declaration matches the prose:

| Lean | Certified content | Prose |
| --- | --- | --- |
| `HaarClassNineWord.P/Q/W`, `w_len` | literal 24-, 24- and 72-letter words; `W.length = 72` by `decide` | README `A`, `B`, 72-letter word. The literal match is checked in §8. |
| `HaarClassNineClosure.bracket_le` | `⁅L G i, L G j⁆ ≤ L G (i+j+1)` for all groups. Proved by induction on j, using the three-subgroups lemma in `G ⧸ L G (i+j+2)`. | standard `[γ_i,γ_j] ≤ γ_{i+j}` |
| `p_id`, `q_id` | `eval P = pT·⁅[x,y],⁅[y,x],x·y⁻¹⁆⁆·pT⁻¹` and `eval Q = qT·⁅[x,y],⁅[y,x],x⁆⁆⁻¹·qT⁻¹` in **every** group | `LEAN.md:9–14` |
| `w_id` | `eval W = (x·x)·⁅eval P, eval Q⁆·(x·x)⁻¹` in every group | "evaluates to a conjugate of their commutator" |
| `p_layer`, `q_layer`, `closes` | `eval P, eval Q ∈ L G 4 = γ₅`; then `L G 9 = ⊥ → eval W = 1` | `[A,B] ∈ γ₁₀` |
| `HaarClassNineGraph.extract`, `normalized`, `map_cycle`, `any_ports` | A shortest repeated interval of a closed, alternating-side, no-bounce walk is an injective even cycle with 4 ≤ k ≤ N. The normalized walk of `W` satisfies this, and right-multiplying layer `true` by `r` transports it. | `README.md:33–38` |
| `HaarClassNine.eval_eq`, `any_ports` | identifies the two `eval` copies and assembles the theorem | headline |

Fidelity checks proved by this lane in `.lake/math-verify-330/Fidelity330.lean`. This is a verifier-only file, not part of the PR. It compiles on both pins, and its axioms are standard (§6).

- **F1** `L_eq`: `L G i = Subgroup.lowerCentralSeries ⊤ i`, by `rfl`.
- **F2** `hyp_iff`: `L G 9 = ⊥ ↔ (Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 9)`. The hypothesis is exactly "class at most nine". It is neither stronger nor weaker.
- **F3** `haarGraph`: a Mathlib `SimpleGraph (Bool × G)` with `Adj := HaarClassNineGraph.adj r s t`.
  - `haarGraph_adj_iff`: `(false,g) ~ (true,h) ↔ h = g*r ∨ h = g*s ∨ h = g*t`.
  - `haarGraph_same_layer`: no edges inside a layer.
- **F4** `egirth_le`: from `L G 9 = ⊥` and distinct ports, `(haarGraph r s t).egirth ≤ 72`. The proof maps Mathlib's `cycleGraph.cycle` through the injective `w` as a `Walk.IsCycle`.
  - `girth_le`: the graph is not acyclic, and `girth ≤ 72`.
  - `main_standard`: the same bound stated with `[Group.IsNilpotent G] (nilpotencyClass G ≤ 9)`.

  Together these say the dossier's conclusion is a true girth bound in Mathlib's own vocabulary.
- **F5** `nonvacuous`: in `Multiplicative (ZMod 3)`, `L _ 9 = ⊥`, and three distinct elements exist. The hypotheses are satisfiable, so the theorem is not vacuous.
- **F6** `w_cyclic`: cyclically adjacent letters of `W` differ, including at the seam. This is a README claim that the Lean proof does not need; it is checked by `decide`.

No weakening, vacuity, circular premise or trivializing hypothesis was found.

Minor prose and provenance observations. None of them affect the verdict or the Lean proof.

1. `README.md:83` labels the Cambridge link `.../S1446788700007734a.pdf/note_on_a_theorem_of_magnus.pdf` as "Sjögren's proof of the Magnus–Witt theorem". Crossref metadata for DOI `10.1017/S1446788700007734` gives **Norman Blackburn**, "Note on a theorem of Magnus", J. Austral. Math. Soc. 10 (1969) 469–474. The attribution label appears wrong. The paper cites Magnus (Math. Ann. 111, 1935; J. Reine Angew. Math. 177, 1937) for the Magnus criterion instead.
2. The header comment of `HaarClassNineGraph.lean:7–8` says the extraction code was adapted from the "class-seven dossier", while `LEAN.md:15–16` says it came from #321's class-eight files. Only the provenance comments disagree.
3. `verify.sh` builds `LEAN_PATH` from `find "$mathlib/.lake" ... '*/.lake/build/lib/lean'`. That assumes a standalone Mathlib checkout whose own `.lake` holds every dependency build. On this machine the dependencies are siblings in the lake-package layout, so the script cannot run unmodified. This lane reproduced its exact per-module `lean` invocations, with an explicit `LEAN_PATH` (§4C).
4. `README.md:85–86` and `LEAN.md:29–31` say that independent replay of the new Lean files is "not yet recorded" or "remains open". This file is a first-hand machine replay at the exact head `68195ddd`. It is not an independent human review.
5. The comparison figure "Exoo–Jajcay … 2(c+1)^2 = 200" (`README.md:77–78`) was not re-derived. The paper reports it as the dossier's statement.

## 3. Toolchains, caches and clean state

**Repository pin.** `lean/lean-toolchain` is `leanprover/lean4:v4.35.0`, and `lean/lakefile.lean` and `lean/lake-manifest.json` pin Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The cache at `/home/derekblair/projects/math/math-proofs/lean/.lake/packages/` has `git rev-parse HEAD` equal to that revision, with 0 tracked changes.

**Dossier pin.** `verify.sh:5–7` asks for Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The cache at `/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/` matches that revision, with 0 tracked changes.

Versions as reported:

- `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`

Compilers were invoked by absolute path under `~/.elan/toolchains/`. Existing dependency oleans were read, and Mathlib was **not** rebuilt. Nothing was installed or downloaded. The only network use was read-only metadata lookups for the references, at `api.crossref.org` and `export.arxiv.org`.

**Clean state.** Before building, these locations were searched for `HaarClassNine*` files ending in `.olean`, `.olean.*`, `.ilean`, `.c`, `.trace` or `.hash`: the worktree, both lake build trees, and `/tmp`, each to depth 8. **None existed.** For each configuration, the driver then:

1. deleted any matching artifacts in the dossier and output directories (deletion lists `stale-removed-*.txt`: all empty);
2. ran `rm -rf` and `mkdir` on the output directory, which then held only its own `env.txt` record when the first module built.

No dossier module was reused from a stale build.

Evidence directory, gitignored under `/.lake`: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-330/.lake/math-verify-330/`. It is on the `/home` volume.

## 4. Build commands and exit codes

Driver: `.lake/math-verify-330/build.sh > .lake/math-verify-330/driver.log 2>&1`, exit 0. The driver records each child's exit code and never stops on a child failure. Its own exit 0 does not mean every child passed; the per-child exits are below. Every child ran from the worktree root, and no source changed between runs. Source hashes before and after were identical: `sources-before.sha256` and `sources-after.sha256`, 16 PR files.

Times are wall-clock seconds.

| Configuration | Word | Closure | Graph | HaarClassNine | Audit330 | Fidelity330 |
| --- | --- | --- | --- | --- | --- | --- |
| **A. repo 4.35.0, normal warnings (primary)** | 0 (0.22) | 0 (2.07) | 0 (3.38) | 0 (0.79) | 0 (0.79) | 0 (1.05) |
| B. repo 4.35.0, `-DwarningAsError=true` | 0 (0.22) | **1** (3.69) | **1** (3.33) | 1 (0.08) | 1 (0.09) | 1 (0.08) |
| C. dossier 4.34.1, `-DwarningAsError=true` | 0 (1.26) | 0 (5.04) | 0 (3.51) | 0 (0.74) | 0 (0.73) | 0 (1.08) |

In B, the `HaarClassNine`, `Audit330` and `Fidelity330` failures are only `unknown module prefix` import errors. They follow from the two rejected upstream modules.

Abbreviations: `D=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-330/research/dossiers/haar-class-nine-girth` and `EV=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-330/.lake/math-verify-330`. The verbatim, unabbreviated commands are in `$EV/build-*/<module>.cmd`.

### A. Repository pin, normal warnings: PASS

```sh
export LEAN_PATH=$EV/build-repo-4.35.0-normal:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean
L=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
$L --trust=0 --root=$D -o $EV/build-repo-4.35.0-normal/HaarClassNineWord.olean $D/HaarClassNineWord.lean        # exit 0
$L --trust=0 --root=$D -o $EV/build-repo-4.35.0-normal/HaarClassNineClosure.olean $D/HaarClassNineClosure.lean  # exit 0
$L --trust=0 --root=$D -o $EV/build-repo-4.35.0-normal/HaarClassNineGraph.olean $D/HaarClassNineGraph.lean      # exit 0
$L --trust=0 --root=$D -o $EV/build-repo-4.35.0-normal/HaarClassNine.olean $D/HaarClassNine.lean                # exit 0
$L --trust=0 --root=$EV -o $EV/build-repo-4.35.0-normal/Audit330.olean $EV/Audit330.lean                        # exit 0
$L --trust=0 --root=$EV -o $EV/build-repo-4.35.0-normal/Fidelity330.olean $EV/Fidelity330.lean                  # exit 0
```

### B. Repository pin, strict: strict-compatibility FAIL (style lints only)

The commands are the same as in A, with `-DwarningAsError=true` after `--trust=0` and output directory `$EV/build-repo-4.35.0-strict`. `LEAN_PATH` is the same as in A, with that output directory first.

### C. Dossier pin, strict: PASS, zero warnings

```sh
export LEAN_PATH=$EV/build-dossier-4.34.1-strict:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/Qq/.lake/build/lib/lean
L=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
$L --trust=0 -DwarningAsError=true --root=$D -o $EV/build-dossier-4.34.1-strict/HaarClassNineWord.olean $D/HaarClassNineWord.lean        # exit 0
$L --trust=0 -DwarningAsError=true --root=$D -o $EV/build-dossier-4.34.1-strict/HaarClassNineClosure.olean $D/HaarClassNineClosure.lean  # exit 0
$L --trust=0 -DwarningAsError=true --root=$D -o $EV/build-dossier-4.34.1-strict/HaarClassNineGraph.olean $D/HaarClassNineGraph.lean      # exit 0
$L --trust=0 -DwarningAsError=true --root=$D -o $EV/build-dossier-4.34.1-strict/HaarClassNine.olean $D/HaarClassNine.lean                # exit 0
$L --trust=0 -DwarningAsError=true --root=$EV -o $EV/build-dossier-4.34.1-strict/Audit330.olean $EV/Audit330.lean                        # exit 0
$L --trust=0 -DwarningAsError=true --root=$EV -o $EV/build-dossier-4.34.1-strict/Fidelity330.olean $EV/Fidelity330.lean                  # exit 0
```

The module logs reproduce the committed `lean-replay9.log` axiom lines exactly.

### Complete warning record

Configuration A, full nonempty compiler diagnostics. Lines are relative to the dossier directory, and each message was followed by `Note: This linter can be disabled with set_option linter.unusedTactic false`.

```text
HaarClassNineClosure.lean:64:60: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
HaarClassNineClosure.lean:68:60: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
HaarClassNineClosure.lean:72:56: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
HaarClassNineGraph.lean:88:45: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
```

Each warning points at the `<;>` in a `norm_num [...] <;> group` line (`p_id`, `q_id`, `w_id`, `path_end`). The linter reports only that this combinator is unnecessary: it should become `;` or be removed. It does not touch the proof's soundness. Configuration B reports the same four as `error:`, followed by `unknown module prefix 'HaarClassNineClosure'` or `'HaarClassNine'` import errors downstream. Configuration C emits no warnings at all. No configuration emitted `declaration uses 'sorry'` or any other incomplete-proof message.

## 5. Prohibited tokens

```sh
grep -RInE --include='*.lean' '\b(sorry|admit|native_decide|axiom)\b' research/dossiers/haar-class-nine-girth   # exit 1 (no matches)
rg -n '\b(sorry|admit|native_decide|axiom)\b' research/dossiers/haar-class-nine-girth --glob '*.lean'          # exit 1 (no matches)
grep -RIn -i "sorry\|admit\|declaration uses" .lake/math-verify-330/build-*/*.log                                # exit 1 (no matches)
```

Counts across the 4 files: `sorry` **0**, `admit` **0**, `native_decide` **0**, `axiom` declarations **0**.

A broader scan looked for `sorryAx`, `unsafe`, `implemented_by`, `@[extern`, `opaque`, `ofReduceBool`, `skipKernelTC`, `debug.`, `run_cmd`, `#eval`, `elab`/`macro`/`syntax` and `set_option`. Its only hits are harmless options:

- `HaarClassNineClosure.lean:10` `maxHeartbeats 6000000`
- `HaarClassNineClosure.lean:11` `linter.unnecessarySeqFocus false`
- `HaarClassNineGraph.lean:11` `maxHeartbeats 8000000`
- `HaarClassNineGraph.lean:12` `maxRecDepth 3000`
- `HaarClassNineGraph.lean:13` `linter.unnecessarySeqFocus false`

## 6. Axiom audit (full output)

Input `.lake/math-verify-330/Audit330.lean` is `import HaarClassNine` followed by `#print axioms` for all 20 public theorems and `#print` of the headline and the definitions it uses. The two private helpers `inBracket` and `bracketCertificate` are covered transitively through `p_layer`, `q_layer` and `closes`. The output is **byte-identical on both pins**, exit 0 in A and C:

```text
'HaarClassNineWord.w_len' depends on axioms: [propext]
'HaarClassNineClosure.bracket_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineClosure.p_id' depends on axioms: [propext, Quot.sound]
'HaarClassNineClosure.q_id' depends on axioms: [propext, Quot.sound]
'HaarClassNineClosure.w_id' depends on axioms: [propext, Quot.sound]
'HaarClassNineClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineGraph.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineGraph.path_end' depends on axioms: [propext, Quot.sound]
'HaarClassNineGraph.good_adj' depends on axioms: [propext, Quot.sound]
'HaarClassNineGraph.port_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineGraph.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNineGraph.unnormalize_inj' does not depend on any axioms
'HaarClassNineGraph.adj_map' depends on axioms: [propext]
'HaarClassNineGraph.map_cycle' depends on axioms: [propext]
'HaarClassNineGraph.as_three' depends on axioms: [propext]
'HaarClassNineGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassNine.eval_eq' depends on axioms: [propext]
'HaarClassNine.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The `#print` part of that output, which begins with the headline statement quoted in §1, also shows `eval`, `port`, `P`, `Q` and `W`; the full text is in `build-*/Audit330.log`. The dossier's own in-file `#print axioms` lines printed the same sets during the module builds. Every set is a subset of {`propext`, `Classical.choice`, `Quot.sound`}, and the headline uses exactly these three.

Fidelity file axioms, byte-identical on both pins, exit 0:

```text
'Fidelity330.L_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fidelity330.hyp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fidelity330.haarGraph_adj_iff' depends on axioms: [propext]
'Fidelity330.haarGraph_same_layer' depends on axioms: [propext]
'Fidelity330.egirth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fidelity330.girth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fidelity330.main_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fidelity330.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fidelity330.w_cyclic' depends on axioms: [propext]
```

## 7. Kernel replays (`leanchecker`, bundled with each toolchain)

Each replay ran in `$EV` with `PATH` led by the toolchain's `bin` and `LEAN_PATH` as in A or C.

```sh
# 4.35.0 (LEAN_PATH as in A), and again with the 4.34.1 toolchain (LEAN_PATH as in C):
leanchecker --verbose HaarClassNineWord HaarClassNineClosure HaarClassNineGraph HaarClassNine
#   4.35.0: exit 0, 6.3 s; 4.34.1: exit 0, 5.4 s
#   output (each pin): replaying HaarClassNine / HaarClassNineGraph / HaarClassNineClosure / HaarClassNineWord
nice -n 10 timeout 2700 leanchecker --verbose --fresh HaarClassNine   # 4.35.0 only: exit 0 after 120 s
#   output: replaying HaarClassNine with --fresh
```

The non-fresh mode re-adds every constant of each module to a kernel environment rebuilt from its imports. `--fresh` replays the headline module's **entire** import closure into an empty kernel environment: Lean core, Batteries, the Mathlib dependencies and all four dossier modules.

## 8. Supplementary replays (outside the Lean certificate)

Each of these exited 0.

- `python3 -I .lake/math-verify-330/literal_check.py research/dossiers/haar-class-nine-girth`. Results:
  - Lean `P`, `Q` and `W` equal README `A`, `B` and the 72-letter word.
  - `reduce(A B rev(A) rev(B)) == W`, after trimming 4 end pairs.
  - Cyclic neighbours are distinct, including at the seam, and the length is even.
  - Prints `LITERAL CHECK PASS`.
- `python3 replay9.py`, run in the dossier directory: `PASS 24 24 72 degree-10 terms 128 first ('1121212122', -1)`.
- `python3 generic_matrix_replay.py`: `PASS 20160 exact upper-triangular coefficient checks`, which matches `generic-matrix.log`.
- `g++ -O3 -std=c++17 research/dossiers/haar-class-nine-girth/search9.cpp -o .lake/math-verify-330/search9`, then `search9 24` and `search9 26`. Both outputs are identical to the committed `search24.log` (`counts 1092 132`) and `search26.log` (`counts 3354 264`).
- `python3 nielsen9.py`: `Nielsen neighborhood: 36 best 72 010120121021012012120120210202101021020120101201212012021021210202102012`. This is a canonical rotation or reflection of `W`; the probe found no improvement.

These runs left a `__pycache__/` in the dossier, created by this lane. It was removed.

## 9. Paper PDF

- Source: `research/dossiers/haar-class-nine-girth/paper.tex`. The author line is "Derek Blair". It contains an exact-scope abstract, Theorem 1, a proof outline that follows the Lean proof (identities (1)–(3), the bracket lemma, extraction), a Lean verification section with the build, axiom and replay results above, a section on material outside the formal proof, and references.
- References: Exoo–Jajcay (EJC 32(4) 554–562, 2011, doi:10.1016/j.ejc.2010.12.003); Elkasapy (arXiv:1610.09725); Keren (arXiv:2611.28382); Magnus (Math. Ann. 111, 1935, doi:10.1007/BF01472217); Magnus (J. Reine Angew. Math. 177, 1937, doi:10.1515/crll.1937.177.105); the dossier at `68195ddd`. Titles, authors and venues were checked against Crossref and arXiv API metadata.
- TeX engine: there is no TeX engine on `PATH` (no `pdflatex`, `xelatex`, `lualatex` or `tectonic`). The existing Tectonic 0.17.0 binary at `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic` was run with `--only-cached` against the existing cache `~/.cache/tectonic`. Nothing was installed or downloaded.
- Compile command, exit **0**:
  ```sh
  /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir .lake/math-verify-330/pdf research/dossiers/haar-class-nine-girth/paper.tex > .lake/math-verify-330/pdf/tectonic.console.log 2>&1
  cp .lake/math-verify-330/pdf/paper.pdf research/dossiers/haar-class-nine-girth/paper.pdf
  ```
- Final TeX log: **0** overfull or underfull boxes, 0 missing characters, 0 undefined references. The console also printed 90 system Fontconfig warnings about `/etc/fonts/conf.d/48-guessfamily.conf`. They are harmless, and no system configuration was changed.
- Rendering: `pdftoppm -r 110 -png` produced 5 pages. Each page was viewed. The title, formulas, the 72-digit word, the module table, the Lean statement block and the references are legible and inside the margins.
- **Delivered:** `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-330/research/dossiers/haar-class-nine-girth/paper.pdf`
  - Pages: **5**
  - File size: **74990 bytes**
  - SHA256: **`ffdeead13b286096f277a133bf25a37cab4efb3f231dda159cb085503b8dfb50`**
  - `pdfinfo`: Creator "LaTeX with hyperref", Producer "xdvipdfmx (0.1)", Page size 612 x 792 pts (letter), PDF version 1.5, not encrypted.
  - `paper.tex` SHA256: `bf2f7f11f5db0327b94e321882844b0be335466b76314e1633aed7b665b07b8f`

## 10. Files changed and handoff

Exactly three new files are left in the worktree, untracked and uncommitted:

1. `research/dossiers/haar-class-nine-girth/paper.tex`
2. `research/dossiers/haar-class-nine-girth/paper.pdf`
3. `research/dossiers/haar-class-nine-girth/VERIFY-330.md`

`BRIEF.md` in the worktree root was already present and untracked, and was not modified. No tracked file changed, and the 16 PR files keep their original hashes. Build outputs, the audit sources (`Audit330.lean`, `Fidelity330.lean`), the driver, logs, page renders and replay outputs are under the gitignored `.lake/math-verify-330/`, 9.4 MB. No home-root files were created.

Disk: the lowest `/home` free space recorded before a build was 1,546,373,853,184 bytes, and the final reading was 1,638,914,613,248 bytes. Both are far above the 100 GB floor. The 32 GB `/tmp` tmpfs held only the agent's own scratch files.

The orchestrator owns any commit, push or merge. It also owns any optional cleanup: addressing the four unused-tactic lints, so that the strict flag can pass on 4.35.0 (to be re-checked on both pins), and fixing the README citation label.
