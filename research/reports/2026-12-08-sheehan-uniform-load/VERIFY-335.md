# VERIFY-335 — uniform-weight parameter barrier

**Verdict: PASS at the requested verified-Lean-proof + rendered-paper-PDF bar.**

Verification date: 2026-12-09 (UTC). PR #335; checked head
`21de6b43875bfae352371e40cd6692264483159b`.

The complete arithmetic obstruction claimed by this dossier is proved for the two
fixed parameters `k = 15` and `k = 16`. This is a scoped method barrier, not a
proof of Sheehan's conjecture, a graph counterexample, or an end-to-end formalization
of the cited graph argument. No PR review gate is claimed or imposed.

## Inputs and exact theorem scope

Read `README.md` and every dossier Lean source. There is no separate `PROOF` file;
the prose proof is the README's “Proof” section. The complete source inventory is
one file: `UniformLoad.lean` (seven theorem declarations).

All seven declarations are polymorphic in
`{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]`, i.e. a linearly
ordered field. The two principal statements are:

- **`UniformLoad.no_k15` (lines 75–81):** for all `a b p : K`,
  `0 ≤ a`, `a < 1`, `0 ≤ b`, `2*b ≤ a`,
  `(1-p)*(1+30*b*a^14) ≤ a`, and `p*(1+15*a^15) ≤ b` imply `False`.
- **`UniformLoad.no_k16` (lines 83–89):** for all `a b p : K`,
  `0 ≤ a`, `a < 1`, `0 ≤ b`, `2*b ≤ a`,
  `(1-p)*(1+32*b*a^15) ≤ a`, and `p*(1+16*a^16) ≤ b` imply `False`.

There is no restriction on `p`; in particular the result applies to every
probability `p` in `[0,1]`. Neither theorem assumes a graph, a local lemma,
a numerical optimizer's result, or the desired contradiction.

The supporting declarations, with their precise scope, are:

| Theorem | Scope |
| --- | --- |
| `tangent` (9–18) | For every natural `n` and `x,t ≥ 0`, `t^(n+1)+(n+1)*t^n*(x-t) ≤ x^(n+1)`. |
| `scalar15` (20–24) | For `0 ≤ a ≤ 1`, `(3/2)*a < 1+15*a^15`. |
| `scalar16` (26–30) | For every `a ≥ 0`, `(3/2)*a < 1+16*a^16`; no upper bound is assumed. |
| `secant` (32–44) | For `c ≥ 0` and `0 ≤ b ≤ B`, `1/(1+c*b) ≤ 1-c*b/(1+c*B)`. |
| `loadBarrier` (46–73) | For `0 ≤ a < 1`, `0 ≤ b`, `2*b ≤ a`, `c ≥ 0`, and `(3/2)*a < 1+c*(a/2)`, the two inequalities `(1-p)*(1+c*b) ≤ a` and `p*(1+c*(a/2)) ≤ b` imply `False`. |

## Fresh build and reproducibility

Working directory for the commands below unless explicitly stated:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-335/research/reports/2026-12-08-sheehan-uniform-load
```

**Version discrepancy, resolved for this verification:** the dossier README (and
the repository's prose overview) describes Lean 4.34.1 / Mathlib `d13f23b7`.
The actual repository `lean/lean-toolchain`, `lean/lakefile.lean`, and
`lean/lake-manifest.json` at this PR head instead pin Lean **4.35.0** / Mathlib
`56a00585`. The required fresh build used the actual repository pin. A second
fresh build also passed with the older README versions. This documentation drift
is recorded, not silently rewritten; no source or pin was changed.

Existing installed binaries were invoked by absolute path, avoiding automatic
installation. Existing local Mathlib and dependency oleans were used read-only;
Mathlib was not rebuilt, downloaded, or modified. All nine cached package revisions
were checked against the repository manifest:

| Package | Verified commit | Exit code |
| --- | --- | --- |
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | 0 |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` | 0 |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` | 0 |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` | 0 |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` | 0 |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` | 0 |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` | 0 |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` | 0 |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` | 0 |

Each revision check used `git -C /home/derekblair/lean-cache/mathlib-56a00585/packages/<package> rev-parse HEAD`.

A new empty temporary output directory was created with
`tempfile.mkdtemp(prefix='math-verify-335-', dir='/tmp')`, yielding
`/tmp/math-verify-335-rucdff_y`. The source inventory and stale-artifact cleanup
were performed before the build by this exact Python fragment (driver exit 0):

```python
leanfiles = sorted(dossier.rglob('*.lean'))
stale = sorted(p for p in dossier.rglob('*') if p.is_file() and
               any(str(p).endswith(s) for s in
                   ('.olean', '.olean.private', '.olean.server', '.ilean')))
for p in stale:
    p.unlink()
```

The stale-artifact list was **empty**. There was no old `UniformLoad` artifact in
the fresh temporary output directory. Both builds elaborated the unchanged source
and emitted new oleans in separate output directories. No dossier module was
loaded from a stale olean.

### Required build: repository pin

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version
```

Exit code: **0**.
```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

The build environment set `LEAN_PATH` to the sorted, colon-separated existing
`*/.lake/build/lib/lean` directories under the cache package root:

```text
/home/derekblair/lean-cache/mathlib-56a00585/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/batteries/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/proofwidgets/.lake/build/lib/lean
```

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-335-rucdff_y/UniformLoad.olean UniformLoad.lean
```

Exit code: **0**.
```text
'UniformLoad.no_k15' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.no_k16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is **1/1 dossier Lean files freshly built**, exit 0, with `--trust=0` and warnings treated as errors.

### Additional replay: README versions

```sh
git -C /home/derekblair/lean-cache/mathlib-d13f23b7/packages/mathlib rev-parse HEAD
```

Exit code: **0**.
```text
d13f23b723b8a846827a245b89c10fc7d3f11612
```
```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --version
```

Exit code: **0**.
```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
```

For this additional build, `LEAN_PATH` was:

```text
/home/derekblair/lean-cache/mathlib-d13f23b7/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/batteries/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-d13f23b7/packages/proofwidgets/.lake/build/lib/lean
```

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-335-rucdff_y/historical/UniformLoad.olean UniformLoad.lean
```

Exit code: **0**.
```text
'UniformLoad.no_k15' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.no_k16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Source identity

```sh
sha256sum UniformLoad.lean
```

Exit code: **0**.
```text
6700ce2bff427e29eabdd5487fd7a12bc6eef26d7a6a5fa761f9593da610a14f  UniformLoad.lean
```

The hash matches the dossier's recorded author-replay hash. No Lean source edits
were needed.

## Forbidden constructs and warnings

```sh
rg -n -w 'sorry|admit|native_decide|axiom' UniformLoad.lean
```

Exit code: **1**.
```sh
grep -nE '\b(sorry|admit|native_decide|axiom)\b' UniformLoad.lean
```

Exit code: **1**.

Both searches produced **no output**. Exit 1 is the expected no-match result.
Counts across all dossier Lean files: `sorry` **0**, `admit` **0**,
`native_decide` **0**, custom `axiom` declarations **0**. The word boundary avoids
confusing the legitimate command `#print axioms` with an `axiom` declaration.

```sh
rg -n -i 'warning|sorry|admit|native_decide|sorryAx' /tmp/math-verify-335-rucdff_y/build-UniformLoad.log /tmp/math-verify-335-rucdff_y/historical-build-UniformLoad.log /tmp/math-verify-335-rucdff_y/axioms-only.log
```

Exit code: **1**.

No output: **zero build warnings** in either fresh compilation and zero axiom-audit
warnings. The compiler's warning-as-error setting independently makes warnings
fatal to the successful builds.

## Full axiom output

The source itself prints axioms for both main theorems; the complete output is
included with each build above. To audit every supporting theorem as well, a
scratch `Axioms.lean` imported the newly built `UniformLoad.olean` and contained:

```lean
import UniformLoad
#print axioms UniformLoad.tangent
#print axioms UniformLoad.scalar15
#print axioms UniformLoad.scalar16
#print axioms UniformLoad.secant
#print axioms UniformLoad.loadBarrier
#print axioms UniformLoad.no_k15
#print axioms UniformLoad.no_k16
```

For this command, `LEAN_PATH` was the required-build path above prefixed with
`/tmp/math-verify-335-rucdff_y:` (the fresh module output directory).

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true /tmp/math-verify-335-rucdff_y/Axioms.lean
```

Exit code: **0**.
```text
'UniformLoad.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.scalar15' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.scalar16' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.secant' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.loadBarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.no_k15' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformLoad.no_k16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every listed theorem depends on exactly `[propext, Classical.choice, Quot.sound]`.
No `sorryAx`, native decision axiom, or custom axiom occurs. A separate initial
scratch inspection also printed the two elaborated main theorem declarations;
its exit code was 0. The exact source statements above agree with those outputs.

## Statement fidelity and non-vacuity

**PASS.** Both main Lean statements match the README's two fixed-parameter
inconsistency claims over a linearly ordered field. The unrestricted `p` is a
stronger result than a probability-only statement, not a weakening. The ordered
field domain has ordinary models such as the rationals and reals. The base
parameter restrictions are consistent (for example `a=b=0`); it is the addition
of the two load inequalities that the proof rules out.

The proof does not hide its central obligation in a hypothesis: the abstract
`loadBarrier` assumes a scalar separation, and `no_k15`/`no_k16` discharge it by
`scalar15`/`scalar16`. Positive denominators follow from nonnegative parameters.
Adding the divided load inequalities eliminates `p`. The secant inequality bounds
the result by an affine function of `b` on `[0,a/2]`, whose endpoint values are
`a` and `(3*a/2)/(1+k*a^k)`, both below one. The tangent lemma uses induction and
nonnegative squares, with rational tangent points `6991/10000` and `7099/10000`.

For `A=1-k*(k-1)*t^k` and `B=k^2*t^(k-1)-3/2`, the rational certificate is
`1+k*a^k-3*a/2 ≥ A+B*a`. Exact rational arithmetic independently confirms
`B<0` and `A+B>0` for `k=15`, and `A>0`, `B>0` for `k=16` (supplementary
calculation exit 0; not a substitute for the Lean proof). Thus `scalar15` needs
`a≤1`, while `scalar16` holds on all `a≥0`.

A second agent independently inspected all seven declarations and the prose
proof and found no weakening, hidden contradictory domain, or trivializing
hypothesis. This is a statement-fidelity cross-check, not a human peer-review
claim or an additional merge gate.

The graph interpretation is contextual and remains outside Lean. The cited
[Liu–Liu–Ning paper, arXiv:2611.06985v1](https://arxiv.org/html/2611.06985v1#S3)
was inspected: Lemma 3.2 uses `k=r−1`; the path base case in Lemma 3.5 has
`g_1=2β`; Lemma 3.6 gives the separate loads `kα^k` and `2kβα^(k−1)`.
These explain the template being obstructed, but are not imported graph results.
The theorem excludes neither improved or combined load estimates, different
sampling laws, nor smaller actual loads. No novelty or priority finding is
established by this verification.

## Paper PDF

Created `paper.tex` with title, author **Derek Blair**, exact-scope abstract,
theorem statements, a faithful algebraic proof, a verification section, scope
limitations, and the dossier's cited reference. The paper explicitly records both
toolchain pairs and the version discrepancy.

The declared `~/.local/bin/tectonic` symlink points to an absent legacy bundled
path; PATH has no `pdflatex` or `latexmk`. Inspection found a working existing
Tectonic binary in the primary runtime. It was invoked directly. No installation
or fallback PDF route was needed. `--only-cached` prevented TeX resource downloads.

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --version
```

Exit code: **0**.
```text
Tectonic 0.17.0
```

The initial compilation (same command below) exited **1** because the cached
default `lmroman17-regular` OpenType font was missing. Selecting the existing
T1-encoded Latin Modern fonts with `fontenc` and `lmodern` fixed it without any
download. The first successful layout draft exited **0** but reported overfull
lines; those were repaired. A subsequent five-page draft exited **0**, and the
final four-page compilation below exited **0**.

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-335-rucdff_y paper.tex
```

Exit code: **0**.
Final compiler output, omitting 90 repetitive host Fontconfig warning lines:

```text
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.out" changed ...
note: Running xdvipdfmx ...
note: Writing `/tmp/math-verify-335-rucdff_y/paper.log` (14.748046875 KiB)
note: Writing `/tmp/math-verify-335-rucdff_y/paper.pdf` (56.947265625 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
```

The omitted host warnings concern the installed Fontconfig configuration. No system settings were changed. The final TeX log contains no overfull/underfull boxes, missing glyph warnings, or unresolved references; all rendered pages were inspected. These host warnings are unrelated to the zero-warning Lean builds.

The generated PDF was copied from the temporary build output into the dossier (exit 0).

```sh
pdfinfo paper.pdf
```

Exit code: **0**.
```text
Title:           A uniform-weight parameter barrier for the second-Hamilton-cycle method
Author:          Derek Blair
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 12:25:42 2026 PST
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
File size:       58314 bytes
Optimized:       no
PDF version:     1.5
```
```sh
pdftoppm -scale-to 1300 -png paper.pdf /tmp/math-verify-335-rucdff_y/final-page
```

Exit code: **0**.
```sh
pdftotext -layout paper.pdf /tmp/math-verify-335-rucdff_y/paper.txt
```

Exit code: **0**.

All four final PNG pages were visually inspected at 1300-pixel page height. The title and author, theorem inequalities, proof equations, certificate table, full hashes, axiom list, and reference are legible. No clipping, overlap, missing glyphs, blank pages, or unresolved citations were found. Page numbering is 1–4, and the reference fits on page 4. Text extraction succeeded and agrees with the manuscript.


- PDF path: `research/reports/2026-12-08-sheehan-uniform-load/paper.pdf`
- Page count: **4**.
- File size: **58314 bytes**.
- SHA-256: **`f63d6f1a968d5f2dd8ea3dfa11087e8dabf25cc66a83544b1fb45a2eba8a36e8`**.

## Worktree handoff and resource checks

Only these requested deliverables were added by this task, all left **uncommitted**:

1. `research/reports/2026-12-08-sheehan-uniform-load/paper.tex`
2. `research/reports/2026-12-08-sheehan-uniform-load/paper.pdf`
3. `research/reports/2026-12-08-sheehan-uniform-load/VERIFY-335.md`

The pre-existing untracked `BRIEF.md` and `launch-codex-lane.sh` were preserved.
Tracked source files and the branch/head remain unchanged. No branch switch,
commit, push, PR creation, merge, or external comment was performed. No packages
were installed or removed. All scratch sources, new oleans, logs, and rendered
page images are in `/tmp/math-verify-335-rucdff_y`; no home-root files were created.

Free space before the builds: **1493399093248 bytes**.
Free space at handoff: **1494323445760 bytes**. A conservative
110 GB guard was checked before each source build; the 100 GB stop floor was
never approached. The report embeds the required build, axiom, and PDF evidence
so the verdict does not depend on preservation of temporary logs.
