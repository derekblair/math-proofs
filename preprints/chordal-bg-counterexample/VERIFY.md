# PR #313 — Lean and paper PDF verification

Authority: Derek's 2026-12-09 instruction replaces the crossed-review task
with proof-and-PDF verification. No crossed-review approval is required
by this verification record. The earlier `REVIEW-313.md` is historical.

Head verified: `90e6ad8e2320c888a135b6d4b90a810d890fed75`.
Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-review-313`.
Scope: all five Lean modules in `research/reports/chordal-bg-counterexample/`,
covering the finite counterexample and the PR's supporting extensions.

**Completed: fresh Lean verification passed and the paper PDF exists in
this worktree at [preprints/chordal-bg-counterexample/paper.pdf](preprints/chordal-bg-counterexample/paper.pdf).**

## Lean result

**Verified: 5/5 proof modules freshly compiled, 29/29 named theorems audited,
zero `sorry`, `admit`, or `native_decide`; only standard axioms.**
One additional axiom-audit module compiled successfully.

No theorem or proof source was changed. The finite result is
`ChordalBG.complete_counterexample`. This build also checks the submitted
supporting statements; it does not turn the prose-only graph extensions
into end-to-end formalizations. In particular `EvenPairCenters.lean`
contains the two abstract lemmas described in the extension note.

### Pins and dependency reuse

`lean/lean-toolchain`: `leanprover/lean4:v4.35.0`.
`lean/lakefile.lean` and `lean/lake-manifest.json` pin Mathlib to
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
The exact binary reported:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)

```

The existing golden cache is
`/home/derekblair/lean-cache/mathlib-56a00585/packages`.
Before this fresh run, each package's actual Git HEAD was compared with
its manifest pin; all nine comparisons passed, as did the cached Mathlib
Lean toolchain comparison:

| Package | Verified revision |
|---|---|
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

`lean/.lake/packages` is the previously verified symlink to that cache.
No dependency install, download, rebuild, remote rewrite, or permission
change was performed in this verification run. Direct pinned Lean
invocation avoids Lake's cached Git-origin normalization issue documented
in the earlier record.

### Fresh build commands and exit codes

Executed from the worktree root:

```bash
python3 lean/.lake/verify-313-20261209/run_verification.py
```

Exit **0**. The driver checked the exact head, pins, source identity,
and forbidden tokens, then created a new output directory whose prior
absence was asserted:
`lean/.lake/verify-313-20261209/olean/`.
It did not reuse the earlier review's compiled extension object.

For each of `ChordalBG`, `CyclicCompletion`, `EvenPairCenters`,
`NearPacking`, and `PredecessorBudget`, the executed compiler command was:

```bash
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  --root="$SRC" -o "$OUT/$MODULE.olean" "$SRC/$MODULE.lean"
```

Here `SRC` is the absolute dossier directory above and `OUT` is the
absolute new object directory. `LEAN_SYSROOT` was the v4.35.0 toolchain
directory. `LEAN_PATH` contained `OUT` followed by each verified cache
package's `.lake/build/lib/lean` directory in manifest order. The exact
arguments and environment are saved in `commands.json` and
`environment.json` in the evidence directory.

| Module | Exit code | Seconds |
|---|---:|---:|
| `ChordalBG.lean` | 0 | 5.789 |
| `CyclicCompletion.lean` | 0 | 2.087 |
| `EvenPairCenters.lean` | 0 | 1.737 |
| `NearPacking.lean` | 0 | 2.088 |
| `PredecessorBudget.lean` | 0 | 2.056 |
| `AxiomAudit.lean (verification driver)` | 0 | 1.891 |

`NearPacking.lean` emitted five deprecation warnings for `dif_pos`,
`dif_neg`, and `push_neg`; no errors. The other proof modules emitted no
warnings. Dependencies were reused from the matching cache, not freshly
rebuilt.

### Zero-sorry screen

Executed `rg -n '\b(sorry|admit|native_decide)\b'` on the five exact Lean
source paths. Exit **1**, empty output: **zero matches**. Ripgrep's exit
1 denotes no match. The run aborted on any other result.

### Complete axiom output

`AxiomAudit.lean` imports the five freshly built modules and executes
`#print axioms` for every named `theorem` declaration in those sources
(29 in total). Its compilation exited **0**. Every output line was parsed
and checked against the allowlist `{propext, Classical.choice, Quot.sound}`.
Verbatim output:

```text
'ChordalBG.near_refl' depends on axioms: [propext]
'ChordalBG.near_symm' depends on axioms: [propext]
'ChordalBG.near_iff_closed' depends on axioms: [propext]
'ChordalBG.no_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.triple_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.pair_except' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.color_patterns' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.every_three_clique_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.supergraph_lower_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.split_independent' depends on axioms: [propext]
'ChordalBG.split_clique' depends on axioms: [propext]
'ChordalBG.every_induced_has_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.no_induced_chordless' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.no_BG_clique_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.domination_number_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.counterexample_not_BG' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalBG.complete_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicCompletion.two_types_miss_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicCompletion.support_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicCompletion.completion_preserves_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicCompletion.completed_misses' depends on axioms: [propext, Classical.choice, Quot.sound]
'EvenPairCenters.two_incoming_four' does not depend on any axioms
'EvenPairCenters.full_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
'NearPacking.preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'NearPacking.splitCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'NearPacking.label_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'PredecessorBudget.local_bound' depends on axioms: [propext, Quot.sound]
'PredecessorBudget.total_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PredecessorBudget.cover_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]

```

### Source identity

Each Lean source matched its exact `HEAD` blob byte-for-byte before
compilation. SHA-256 values:

```text
aa474ed1d20d432ea5992e2b5b681d45c5f7eb8b0ad2646319561c1612454153  ChordalBG.lean
0eef31fa4fa480162c399ea03bcbb2716dd95ab6b092e9b97a95cd821da68c59  CyclicCompletion.lean
cb2b5ee4be8cc974c3620b5ce8c69aa3147804665c8b811c7640a9b7c7866437  EvenPairCenters.lean
416a34cb63ec4869bd604d55093c95142cc247bfde9b3595f0a47c6d4eaad11c  NearPacking.lean
6211892dcf6be11493db6b90ffa3cb4d6e16df80a3c0d52753b9309ff49c5844  PredecessorBudget.lean
```

## Paper PDF

**Present and built successfully:**
[preprints/chordal-bg-counterexample/paper.pdf](preprints/chordal-bg-counterexample/paper.pdf).

Absolute path:
`/home/derekblair/projects/math/math-proofs/worktrees/math-review-313/preprints/chordal-bg-counterexample/paper.pdf`.

The inspected PR head contained no corresponding paper PDF or TeX source.
Following the instruction to build the missing PDF in the worktree, this
run created the editable
[paper.tex](preprints/chordal-bg-counterexample/paper.tex) and compiled
it to the PDF. Both are new, untracked worktree artifacts for Bossman's
handoff; they are not yet part of the committed PR head.

The paper packages all five existing mathematical prose documents:
`README.md`, `NEAR-PACKING.md`, `SIX-LEAF.md`, `PREDECESSOR-BUDGET.md`, and
`EVEN-PAIR-CENTERS.md` from the dossier. It states the finite theorem and
the extensions with their existing formalization boundaries. Historical
computation counts are identified as dossier reports, not computations
rerun during this task. Its verification section records the fresh
five-module, 29-theorem check above.

The existing bundled **Tectonic 0.17.0** was used offline with cached TeX
resources. Final command, run from the worktree root:

```bash
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
  --only-cached --keep-logs \
  --outdir /home/derekblair/projects/math/math-proofs/worktrees/math-review-313/lean/.lake/verify-313-pdf \
  preprints/chordal-bg-counterexample/paper.tex
```

**Exit 0.** The generated `paper.pdf` was copied from the build directory
to the final paper path above. An initial offline attempt exited 1 on
the uncached, unnecessary `inputenc` package; optional `inputenc` and
`enumitem` dependencies were removed from the new source. No package was
installed or downloaded. A draft margin overflow was corrected before
the final successful build. The final TeX log has no overfull/underfull
box warnings; host Fontconfig configuration warnings did not prevent
generation or cause missing glyphs.

`pdfinfo` exited 0 and confirmed **7 pages**, letter size, PDF 1.5,
unencrypted, **77,127 bytes**. All seven final pages were rendered with
Poppler and visually inspected during production: no clipped text,
overflow, missing mathematical glyphs, overlaps, or unresolved references.

SHA-256:

```text
309fd14a41881f65f132d40158023db6d0efa616420252019a4419b7f3f86031  paper.pdf
a4caf736f77f0a8ac6734762967132860a530d2d6706e14d4d3aba6f88245ab2  paper.tex
```

PDF command record, logs, metadata, extracted text, page renders, and
production evidence are in `lean/.lake/verify-313-pdf/`.

## Evidence and handoff

Build script, exact command records, environment, pin comparison,
per-module logs, axiom driver/output, source hashes, and summary:
`lean/.lake/verify-313-20261209/` (local ignored build evidence).
The essential build and axiom output is also preserved in this file.

Final integrity checks: HEAD remains the SHA named above; tracked and
staged diffs are empty; all five Lean source hashes still match the
compiled inputs. The new deliverables are `VERIFY.md`,
`preprints/chordal-bg-counterexample/paper.tex`, and
`preprints/chordal-bg-counterexample/paper.pdf`, all untracked. `/home`
remains above the required 100 GB free-space floor.

No commit, push, merge, GitHub comment, installation, or interaction with
other tmux sessions was performed. Bossman owns the merge decision under
the new proof-plus-PDF rule.
