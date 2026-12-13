# VERIFY-321 — verified proof and paper PDF

**Verdict: PASS at Derek's requested verified-proof + PDF bar.**

All four dossier Lean sources freshly compile with `--trust=0` under the actual repository pin (Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). All 28 public theorems were audited; only standard axioms occur. The prohibited-token scans have zero hits, and there are no incomplete-proof warnings. The paper PDF was compiled offline and all four pages were rendered and visually inspected.

**Separate strict-build result: FAIL under the repository pin when adding `-DwarningAsError=true`.** Four unused-tactic style warnings become errors. No linter was disabled and no proof source was altered. A second completely fresh build with normal warning handling succeeds; it is this build that establishes proof verification on the repository pin. The brief requires zero proof holes/prohibited declarations, not zero stylistic warnings. Under the dossier's documented older pin, all four strict builds also pass. This PASS does **not** certify a warning-free strict build under 4.35.0 or silently waive that separate failure.

Date: December 9, 2026. Owner: Derek Blair. Task: `/tmp/brief-math-verify-321.md`.
Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321`.
Verified HEAD: `98de49f329c68961395c8dba5a9beca3efefaa95` (PR #321).
No branch switch, commit, push, PR creation/merge, or comment was performed.

## Exact scope and statement fidelity

The written proof is in `README.md:5–24`; there is no separate PROOF file in this dossier. Every Lean file in the dossier, recursively, is one of the four listed below.

The main theorem is `HaarClassEight.any_ports` (`HaarClassEight.lean:20`):

```lean
variable {G : Type*} [Group G]
theorem any_ports (nil : L G 8 = ⊥) (r s t : G)
    (hr : r ≠ s) (ht : r ≠ t) (hs : s ≠ t) :
    ∃ k, 4 ≤ k ∧ k ≤ 68 ∧ Even k ∧
      HaarClassEightGraph.HasPortCycle r s t k
```

Here `L G i = (⊤ : Subgroup G).lowerCentralSeries i`, so `L G 0 = G`, `L G (i+1) = [L G i,G]`, and `L G 8 = ⊥` is exactly the conventional `γ₉(G) = {1}`, or nilpotency class at most eight. It does not mean exact class eight or class at most seven.

The vertices are `Bool × G`; original-port adjacency joins `(false,g)` to `(true,g*r)`, `(true,g*s)`, and `(true,g*t)`, with the symmetric relation in the other direction (`HaarClassEightGraphGeneric.lean:133`). Distinct ports make this a simple cubic bipartite graph. `HasPortCycle` (`:160`) supplies an **injective** map `Fin k → Bool × G` and adjacency at every successive index modulo `k`. With even `4 ≤ k ≤ 68`, it is an actual simple even cycle. Although the conclusion uses an explicit cycle predicate rather than Mathlib's `SimpleGraph.girth`, it implies the claimed ordinary girth bound.

There is no finiteness, group-order, exponent, generation, connectivity, supplied-cycle, or unproved closure hypothesis in the final theorem. The similarly named `HaarClassEightGraph.any_ports` is conditional on closure, but the final theorem explicitly discharges that premise using `HaarClassEightClosure.closes`. No weakening, circular premise, or general vacuity was found; admissible distinct triples exist, for example in abelian groups with at least three elements.

Supporting statements and proof correspondence:

| Module / declarations | Precisely certified content |
| --- | --- |
| `HaarClassEightWord`: `a_coord`, `b_coord`, `c_coord`, `d_coord`, `p_literal`, `q_literal`, `w_literal`, `w_len`, `w_cyclic` | Four exact class-two coordinate triples, three exact reduction/rotation identities, length 68, and cyclically unequal adjacent port labels, all by kernel `decide`. |
| `HaarClassEightClosure.bracket_le` | For arbitrary groups and natural `i,j`, `[L_i,L_j] ≤ L_(i+j+1)`, proved by induction and the three-subgroups lemma in a quotient. |
| `p_id`, `q_id`, `w_id`; `p_layer`, `q_layer` | Explicit nested commutator identities establish `eval(P) ∈ L₄ = γ₅`, `eval(Q) ∈ L₃ = γ₄`, and that `eval(W)` is a conjugate of their commutator. |
| `HaarClassEightClosure.closes` | `L G 8 = ⊥` implies that the literal 68-port word evaluates to 1 for every pair of generators. |
| `HaarClassEightGraph.extract`, `normalized`, `any_ports` | A closed walk with alternating sides and no two-step bounce contains an injective even cycle; normalized ports and then original ports receive it. These generic statements have explicit walk/closure hypotheses, discharged in the final result. |
| `HaarClassEight.eval_eq`, `any_ports` | Identify the two evaluation definitions and assemble the universal theorem with no remaining closure premise. |

The prose uses class-two collection in the free group to justify the leaf layers. Lean instead proves direct nested commutator identities in every target group; this supplies the same memberships without a missing collection/Magnus bridge. Normalization uses `s*r⁻¹,t*r⁻¹`; multiplying right-side labels by `r` transports the cycle back injectively. The shortest positive repeated-vertex interval has distinct proper vertices, even length, and no length-two bounce. This faithfully establishes the stated ordinary upper bound.

Scope exclusions are material:

- The cycle length need not be 68 or a power of two. No universal 64-cycle theorem, sharpness/optimality, or Erdős–Gyárfás resolution is proved.
- The README's additional girth `>34` implies simplicity of this particular walk is a written refinement, not an exported Lean theorem here.
- Magnus degree-nine nonvanishing and the limited search are external computations, not part of the Lean certificate. The small `replay.py` was separately run successfully below; it does not extend Lean scope.
- The `lift/` supplement's latest claims are 24 parameter choices with least dyadic simple-cycle length exactly 64: eight have exact ordinary girth 54, and sixteen have girth at least 58. Pairwise nonisomorphism is not claimed. These lower-example censuses and witnesses were **not** rerun or Lean-certified in this verification.
- `lift/README.md:40` retains a dated statement that the upper result is not Lean; that status is stale. The top-level README and formal sources contain the completed upper proof.

An independent source-only sub-agent also reviewed the statements and the paper. Its records are `/tmp/math-verify-321-fidelity.md` and `/tmp/math-verify-321-paper-review.md`. Its free-group qualification for odd rotations was incorporated in the manuscript. This was supporting review, not an additional PR review gate; the builds and output inspection below were performed first-hand by the main lane.

## Toolchains, caches, and clean state

The actual `lean/lean-toolchain`, `lean/lakefile.lean`, and `lean/lake-manifest.json` pin Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dossier `README.md:42` and `verify.sh:5–7` instead specify Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Both were checked, but the repository pin determines the requested primary result.

The installed compilers were invoked by their absolute paths, avoiding any automatic toolchain download. Existing Mathlib caches were read from the two paths below; each cache's `git rev-parse HEAD` matched the selected revision (exit 0), and both Mathlib source working trees had no tracked changes. Dependency oleans were reused. No Mathlib build, cache download, installation, or system alteration occurred.

Before building, the runner enumerated the dossier and removed any matching module `.olean`, `.olean.private`, `.olean.server`, or `.ilean` artifacts; **none existed**. Each build used a separate initially empty output directory under `/tmp/math-verify-321-evidence/`, cleared of any matching module outputs before that run. Thus no dossier module was reused from a stale build. The complete clean-state record is `/tmp/math-verify-321-evidence/clean-state.json`.

Drivers, both exit 0:

```sh
python3 /tmp/math-verify-321-build.py > /tmp/math-verify-321-build.log 2>&1
python3 /tmp/math-verify-321-repo-build.py > /tmp/math-verify-321-repo-build.log 2>&1
```

The first driver records each child exit, including failures, and then completes both environments; its own exit 0 must not be mistaken for every child build passing. The second driver performs a fresh repository-pin build with ordinary warning handling. Exact child commands and individual exits follow. All commands ran from the worktree root. No source file changed between runs.

## Build commands and exit codes

### A. Repository pin, normal warning handling — primary PASS

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
```

Exact environment:

```sh
export LEAN_PATH=/tmp/math-verify-321-evidence/build-4.35.0-standard:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

| Source/module | Exit | Seconds |
| --- | ---: | ---: |
| `HaarClassEightWord.lean` | 0 | 0.43 |
| `HaarClassEightClosure.lean` | 0 | 1.97 |
| `HaarClassEightGraphGeneric.lean` | 0 | 3.13 |
| `HaarClassEight.lean` | 0 | 0.78 |
| `Audit321.lean` | 0 | 0.81 |

Exact commands (the audit input is recorded below):

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0-standard/HaarClassEightWord.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightWord.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0-standard/HaarClassEightClosure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0-standard/HaarClassEightGraphGeneric.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightGraphGeneric.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0-standard/HaarClassEight.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEight.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 --root=/tmp/math-verify-321-evidence -o /tmp/math-verify-321-evidence/build-4.35.0-standard/Audit321.olean /tmp/math-verify-321-evidence/Audit321.lean
# exit 0
```

### B. Repository pin, warnings as errors — strict compatibility FAIL

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
```

Exact environment:

```sh
export LEAN_PATH=/tmp/math-verify-321-evidence/build-4.35.0:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

| Source/module | Exit | Seconds |
| --- | ---: | ---: |
| `HaarClassEightWord.lean` | 0 | 4.18 |
| `HaarClassEightClosure.lean` | 1 | 16.98 |
| `HaarClassEightGraphGeneric.lean` | 1 | 16.93 |
| `HaarClassEight.lean` | 1 | 0.18 |
| `Audit321.lean` | 1 | 0.19 |

Exact commands (the audit input is recorded below):

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0/HaarClassEightWord.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightWord.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0/HaarClassEightClosure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean
# exit 1
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0/HaarClassEightGraphGeneric.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightGraphGeneric.lean
# exit 1
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.35.0/HaarClassEight.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEight.lean
# exit 1
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true --root=/tmp/math-verify-321-evidence -o /tmp/math-verify-321-evidence/build-4.35.0/Audit321.olean /tmp/math-verify-321-evidence/Audit321.lean
# exit 1
```

### C. Dossier documented older pin, warnings as errors — PASS

```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
```

Exact environment:

```sh
export LEAN_PATH=/tmp/math-verify-321-evidence/build-4.34.1:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs-cachetest/.lake/packages/proofwidgets/.lake/build/lib/lean
```

| Source/module | Exit | Seconds |
| --- | ---: | ---: |
| `HaarClassEightWord.lean` | 0 | 4.78 |
| `HaarClassEightClosure.lean` | 0 | 11.96 |
| `HaarClassEightGraphGeneric.lean` | 0 | 8.15 |
| `HaarClassEight.lean` | 0 | 1.57 |
| `Audit321.lean` | 0 | 1.71 |

Exact commands (the audit input is recorded below):

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.34.1/HaarClassEightWord.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightWord.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.34.1/HaarClassEightClosure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.34.1/HaarClassEightGraphGeneric.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightGraphGeneric.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth -o /tmp/math-verify-321-evidence/build-4.34.1/HaarClassEight.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEight.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --trust=0 -DwarningAsError=true --root=/tmp/math-verify-321-evidence -o /tmp/math-verify-321-evidence/build-4.34.1/Audit321.olean /tmp/math-verify-321-evidence/Audit321.lean
# exit 0
```

## Prohibited-token scan and complete warning record

Both recursive source scans returned **exit 1 (no matches)**, not a scan error:

```sh
rg -n '\b(sorry|admit|native_decide|axiom)\b' research/dossiers/haar-class-eight-girth --glob '*.lean'
grep -RInE --include='*.lean' '\b(sorry|admit|native_decide|axiom)\b' research/dossiers/haar-class-eight-girth
```

Counts across all four files: `sorry` **0**, `admit` **0**, `native_decide` **0**, `axiom` declarations **0**. The whole-token scan is stricter than a declaration-only scan. Build logs contain zero `sorry`/incomplete-proof warnings; axiom audits contain no `sorryAx` or nonstandard axioms.

The complete nonempty build output for the two modules with repository-pin warnings is reproduced here; other successfully built modules emitted only axiom output, covered in the complete audit below:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean:64:58: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean:69:54: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean:74:56: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'HaarClassEightClosure.bracket_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightGraphGeneric.lean:88:45: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'HaarClassEightGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Strict repository-pin failures, full output for each failed command:

`HaarClassEightClosure`, exit 1:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean:64:58: error: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean:69:54: error: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightClosure.lean:74:56: error: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'HaarClassEightClosure.bracket_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`HaarClassEightGraphGeneric`, exit 1:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEightGraphGeneric.lean:88:45: error: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'HaarClassEightGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`HaarClassEight`, exit 1:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/HaarClassEight.lean:1:0: error: unknown module prefix 'HaarClassEightClosure'

No directory 'HaarClassEightClosure' or file 'HaarClassEightClosure.olean' in the search path entries:
/tmp/math-verify-321-evidence/build-4.35.0
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/lib/lean
```

`Audit321`, exit 1:

```text
/tmp/math-verify-321-evidence/Audit321.lean:1:0: error: unknown module prefix 'HaarClassEight'

No directory 'HaarClassEight' or file 'HaarClassEight.olean' in the search path entries:
/tmp/math-verify-321-evidence/build-4.35.0
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean
/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/lib/lean
```

The final-module and audit import errors in that strict run are consequences of the preceding rejected module builds. Normal-mode repository-pin builds retain all four style warnings but emit the needed fresh oleans and finish successfully. No warnings occur in the strict 4.34.1 builds.

## Full axiom audit

All 28 public theorems were audited, covering every main theorem and all exported helpers. The two private closure helpers are transitively covered by their consumers. Exact input `/tmp/math-verify-321-evidence/Audit321.lean`:

```lean
import HaarClassEight

#print axioms HaarClassEightWord.a_coord
#print axioms HaarClassEightWord.b_coord
#print axioms HaarClassEightWord.c_coord
#print axioms HaarClassEightWord.d_coord
#print axioms HaarClassEightWord.p_literal
#print axioms HaarClassEightWord.q_literal
#print axioms HaarClassEightWord.w_literal
#print axioms HaarClassEightWord.w_len
#print axioms HaarClassEightWord.w_cyclic
#print axioms HaarClassEightClosure.bracket_le
#print axioms HaarClassEightClosure.p_id
#print axioms HaarClassEightClosure.q_id
#print axioms HaarClassEightClosure.w_id
#print axioms HaarClassEightClosure.p_layer
#print axioms HaarClassEightClosure.q_layer
#print axioms HaarClassEightClosure.closes
#print axioms HaarClassEightGraph.extract
#print axioms HaarClassEightGraph.path_end
#print axioms HaarClassEightGraph.good_adj
#print axioms HaarClassEightGraph.port_inj
#print axioms HaarClassEightGraph.normalized
#print axioms HaarClassEightGraph.unnormalize_inj
#print axioms HaarClassEightGraph.adj_map
#print axioms HaarClassEightGraph.map_cycle
#print axioms HaarClassEightGraph.as_three
#print axioms HaarClassEightGraph.any_ports
#print axioms HaarClassEight.eval_eq
#print axioms HaarClassEight.any_ports

#print HaarClassEight.any_ports
#print HaarClassEightClosure.L
#print HaarClassEightGraph.HasPortCycle
#print HaarClassEightGraph.adj
```

### Repository pin 4.35.0, exit 0

Full stdout/stderr, including printed theorem and definition bodies:

```text
'HaarClassEightWord.a_coord' depends on axioms: [propext]
'HaarClassEightWord.b_coord' depends on axioms: [propext]
'HaarClassEightWord.c_coord' depends on axioms: [propext]
'HaarClassEightWord.d_coord' depends on axioms: [propext]
'HaarClassEightWord.p_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightWord.q_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightWord.w_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightWord.w_len' depends on axioms: [propext]
'HaarClassEightWord.w_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.bracket_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.p_id' depends on axioms: [propext, Quot.sound]
'HaarClassEightClosure.q_id' depends on axioms: [propext, Quot.sound]
'HaarClassEightClosure.w_id' depends on axioms: [propext, Quot.sound]
'HaarClassEightClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.path_end' depends on axioms: [propext, Quot.sound]
'HaarClassEightGraph.good_adj' depends on axioms: [propext, Quot.sound]
'HaarClassEightGraph.port_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.unnormalize_inj' does not depend on any axioms
'HaarClassEightGraph.adj_map' depends on axioms: [propext]
'HaarClassEightGraph.map_cycle' depends on axioms: [propext]
'HaarClassEightGraph.as_three' depends on axioms: [propext]
'HaarClassEightGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEight.eval_eq' depends on axioms: [propext]
'HaarClassEight.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
theorem HaarClassEight.any_ports.{u_1} : ∀ {G : Type u_1} [inst : Group G],
  HaarClassEightClosure.L G 8 = ⊥ →
    ∀ (r s t : G), r ≠ s → r ≠ t → s ≠ t → ∃ k, 4 ≤ k ∧ k ≤ 68 ∧ Even k ∧ HaarClassEightGraph.HasPortCycle r s t k :=
fun {G} [Group G] nil r s t hr ht hs =>
  HaarClassEightGraph.any_ports r s t
    (Eq.mpr (id (congrArg (fun _a => _a = 1) (HaarClassEight.eval_eq (s * r⁻¹) (t * r⁻¹) true HaarClassEightWord.W)))
      (HaarClassEightClosure.closes nil (s * r⁻¹) (t * r⁻¹)))
    hr ht hs
@[reducible] def HaarClassEightClosure.L.{u_2} : (G : Type u_2) → [inst : Group G] → ℕ → Subgroup G :=
fun G [Group G] i => ⊤.lowerCentralSeries i
def HaarClassEightGraph.HasPortCycle.{u_1} : {G : Type u_1} → [Group G] → G → G → G → ℕ → Prop :=
fun {G} [Group G] r s t k =>
  ∃ w, Function.Injective w ∧ ∀ (i : Fin k), HaarClassEightGraph.adj r s t (w i) (w ⟨(↑i + 1) % k, ⋯⟩)
def HaarClassEightGraph.adj.{u_1} : {G : Type u_1} → [Group G] → G → G → G → Bool × G → Bool × G → Prop :=
fun {G} [Group G] r s t a b =>
  if a.1 = true then b.1 = false ∧ (a.2 = b.2 * r ∨ a.2 = b.2 * s ∨ a.2 = b.2 * t)
  else b.1 = true ∧ (b.2 = a.2 * r ∨ b.2 = a.2 * s ∨ b.2 = a.2 * t)
```

### Documented pin 4.34.1, exit 0

Full stdout/stderr, including printed theorem and definition bodies:

```text
'HaarClassEightWord.a_coord' depends on axioms: [propext]
'HaarClassEightWord.b_coord' depends on axioms: [propext]
'HaarClassEightWord.c_coord' depends on axioms: [propext]
'HaarClassEightWord.d_coord' depends on axioms: [propext]
'HaarClassEightWord.p_literal' depends on axioms: [propext]
'HaarClassEightWord.q_literal' depends on axioms: [propext]
'HaarClassEightWord.w_literal' depends on axioms: [propext]
'HaarClassEightWord.w_len' depends on axioms: [propext]
'HaarClassEightWord.w_cyclic' depends on axioms: [propext]
'HaarClassEightClosure.bracket_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.p_id' depends on axioms: [propext, Quot.sound]
'HaarClassEightClosure.q_id' depends on axioms: [propext, Quot.sound]
'HaarClassEightClosure.w_id' depends on axioms: [propext, Quot.sound]
'HaarClassEightClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.path_end' depends on axioms: [propext, Quot.sound]
'HaarClassEightGraph.good_adj' depends on axioms: [propext, Quot.sound]
'HaarClassEightGraph.port_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEightGraph.unnormalize_inj' does not depend on any axioms
'HaarClassEightGraph.adj_map' depends on axioms: [propext]
'HaarClassEightGraph.map_cycle' depends on axioms: [propext]
'HaarClassEightGraph.as_three' depends on axioms: [propext]
'HaarClassEightGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEight.eval_eq' depends on axioms: [propext]
'HaarClassEight.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
theorem HaarClassEight.any_ports.{u_1} : ∀ {G : Type u_1} [inst : Group G],
  HaarClassEightClosure.L G 8 = ⊥ →
    ∀ (r s t : G), r ≠ s → r ≠ t → s ≠ t → ∃ k, 4 ≤ k ∧ k ≤ 68 ∧ Even k ∧ HaarClassEightGraph.HasPortCycle r s t k :=
fun {G} [Group G] nil r s t hr ht hs =>
  HaarClassEightGraph.any_ports r s t
    (Eq.mpr (id (congrArg (fun _a => _a = 1) (HaarClassEight.eval_eq (s * r⁻¹) (t * r⁻¹) true HaarClassEightWord.W)))
      (HaarClassEightClosure.closes nil (s * r⁻¹) (t * r⁻¹)))
    hr ht hs
@[reducible] def HaarClassEightClosure.L.{u_2} : (G : Type u_2) → [inst : Group G] → ℕ → Subgroup G :=
fun G [Group G] i => ⊤.lowerCentralSeries i
def HaarClassEightGraph.HasPortCycle.{u_1} : {G : Type u_1} → [Group G] → G → G → G → ℕ → Prop :=
fun {G} [Group G] r s t k =>
  ∃ w, Function.Injective w ∧ ∀ (i : Fin k), HaarClassEightGraph.adj r s t (w i) (w ⟨(↑i + 1) % k, ⋯⟩)
def HaarClassEightGraph.adj.{u_1} : {G : Type u_1} → [Group G] → G → G → G → Bool × G → Bool × G → Prop :=
fun {G} [Group G] r s t a b =>
  if a.1 = true then b.1 = false ∧ (a.2 = b.2 * r ∨ a.2 = b.2 * s ∨ a.2 = b.2 * t)
  else b.1 = true ∧ (b.2 = a.2 * r ∨ b.2 = a.2 * s ∨ b.2 = a.2 * t)
```

Every printed axiom set is a subset of `{propext, Classical.choice, Quot.sound}`. The final theorem uses exactly these three on both pins. The 4.35.0 literal-certificate axiom sets differ from some 4.34.1 sets, but all remain standard; no larger or custom assumption is hidden by the summary.

## Source integrity and supplemental replay

From the dossier directory, `sha256sum -c LEAN-SHA256SUMS` exited 0 before and after verification:

```text
HaarClassEight.lean: OK
HaarClassEightClosure.lean: OK
HaarClassEightGraphGeneric.lean: OK
HaarClassEightWord.lean: OK
verify.sh: OK
```

Original manifest (unchanged):

```text
68df82fb3974c3f632d82926527dd14c4a1ea3eb1047e13d9e7989c32d9732e4  HaarClassEight.lean
6909e076d41099d2faaa93527746382981f7bc1b91db1d2de1547b17f2eb8579  HaarClassEightClosure.lean
67c77392041a20a0bf380242654824c4c46d001986b2c5e8858830f9a01d6123  HaarClassEightGraphGeneric.lean
3b710399d7c6d0dfed33cb9d95f6c23d847928b16a5670e127214db9d4ddccf1  HaarClassEightWord.lean
53404ca198760442e362abfceeea981d9f79717fc74546d6547184c835e51bd3  verify.sh
```

From the worktree root, `python3 research/dossiers/haar-class-eight-girth/replay.py` exited 0 with full output:

```text
length 68 truncation through degree 8 vanishes
P degree 5 terms 8 max abs 4
Q degree 4 terms 8 max abs 3
W degree 9 terms 110 max abs 18
explicit commutator certificates pass
```

No optional C++ search or large lower-example census was run.

## Paper PDF

The manuscript is `research/dossiers/haar-class-eight-girth/paper.tex`, with author line **Derek Blair**, exact-scope abstract, theorem, proof outline, verification results, and references cited in the dossier. The existing Tectonic 0.17.0 bundled runtime was found locally; the older `~/.local/bin/tectonic` symlink is stale. The live engine was invoked with `--only-cached`, so no TeX packages or engine were installed/downloaded.

Final compile command, exit **0**:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-321-evidence research/dossiers/haar-class-eight-girth/paper.tex > /tmp/math-verify-321-evidence/tectonic.log 2>&1
```

Inspection/delivery commands, each exit **0**:

```sh
pdfinfo /tmp/math-verify-321-evidence/paper.pdf
pdftoppm -scale-to 1100 -png /tmp/math-verify-321-evidence/paper.pdf /tmp/math-verify-321-evidence/review-page
pdftotext -layout /tmp/math-verify-321-evidence/paper.pdf /tmp/math-verify-321-evidence/paper.txt
cp /tmp/math-verify-321-evidence/paper.pdf research/dossiers/haar-class-eight-girth/paper.pdf
sha256sum research/dossiers/haar-class-eight-girth/paper.pdf
stat -c '%s bytes' research/dossiers/haar-class-eight-girth/paper.pdf
```

The final four rendered pages (`review-page-1.png` through `review-page-4.png`) were individually viewed. The title, formulas, 68-digit word, module table, verification text, and references are legible and within the page margins. Earlier line overflows were corrected in the LaTeX and the PDF recompiled. The final TeX log has **zero overfull/underfull boxes**, no unresolved-reference warnings, and no TeX errors. System Fontconfig warnings about `/etc/fonts/conf.d/48-guessfamily.conf` persist in the console log, but compilation exits 0 and the rendered fonts are correct; no system configuration was changed.

Delivered artifact:

- Path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-321/research/dossiers/haar-class-eight-girth/paper.pdf`
- Page count: **4**
- File size: **65523 bytes**
- SHA256: **`3ad8eb0c9983d39d6baa2bcb94946511f8c3e6e64492fa95247b4c898bbbb846`**

Full final `pdfinfo` output:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 15:31:46 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           4
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       65523 bytes
Optimized:       no
PDF version:     1.5
```

The cited Exoo–Jajcay paper's title, authors, venue/pages and DOI were checked against publisher/indexed metadata and institutional bibliography; Elkasapy's title/author/year were checked at the arXiv abstract. The paper cites [Exoo–Jajcay, DOI 10.1016/j.ejc.2010.12.003](https://doi.org/10.1016/j.ejc.2010.12.003), [Elkasapy, arXiv:1610.09725](https://arxiv.org/abs/1610.09725), and the related repository dossiers. No priority or best-known claim was inferred. Discovery notes: `/tmp/math-verify-321-pdf-tooling.md`.

## Files changed and handoff

Exactly these three new, uncommitted and unstaged files are left in the worktree:

1. `research/dossiers/haar-class-eight-girth/paper.tex`
2. `research/dossiers/haar-class-eight-girth/paper.pdf`
3. `research/dossiers/haar-class-eight-girth/VERIFY-321.md`

The four Lean sources, `verify.sh`, README files, pins, and hash manifest remain unchanged. No tracked source changes were present initially. Build outputs, audit source, logs, renderings, and supporting review records remain under `/tmp/math-verify-321*`; no home-root output files were created. The three deliverables are not ignored by Git and are ready for orchestrator harvest without a force-add.

Disk availability stayed around 1.49 TB throughout; the minimum recorded free space before a Lean build was **1,490,248,548,352 bytes**. Final observed availability was **1,490,204,835,840 bytes**, far above the 100 GB stop floor.

The proof-plus-PDF bar is met with the explicit strict-warning compatibility limitation above. The orchestrator owns any future source/style cleanup, commit, push, or merge.
