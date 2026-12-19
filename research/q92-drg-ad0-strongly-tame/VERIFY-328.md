# VERIFY-328 — verified proof and paper PDF

**Verdict: PASS at the requested verified-proof + PDF bar, for the explicitly partial result below.**

Date: 2026-12-09. Verification owner: `math-verify-328` (primary agent with independent read-only fidelity/source checks).
Verified head: `748659ee9764939f54888722b32c8e1b187b00e0`. Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-328`.
Brief: `/tmp/brief-math-verify-328.md`. Original tracked sources remain unchanged. No branch switch, commit, push, PR action, or posted comment occurred.

The seven dossier modules freshly compile using the exact repository pin, the eight principal/supporting audit targets have only standard axioms, and the authored paper compiles and renders. Q9.2 is not settled. This verdict applies to the main theorem, corollary, and exact supporting Lean statements; the auxiliary prose inaccuracies identified in §5 are explicitly flagged and qualified in the new paper.

## 1. Exact scope and declarations

The ambient context is a finite vertex type `V` with decidable equality, a simple graph `G` with decidable adjacency, and functions `b c a : ℕ → ℕ`. `TQ.IsDRG G b c a` requires connectedness and uniform outward, same-level, and inward neighbor counts at every realized distance (`TQ/Defs.lean:74`). It contains no matching or tameness assumption. The inward count uses `dist u w + 1 = dist u v`, so the distance-zero case is handled correctly. Entries beyond the diameter are unconstrained.

Exact primary declarations (ambient variables as above):

```lean
theorem stronglyTame_of_a_eq_zero (hG : IsDRG G b c a) (x y : V)
    (h0 : a (G.dist x y) = 0) : StronglyTame G x y

theorem stronglyTame_of_bipartite (hG : IsDRG G b c a)
    (hbip : G.IsBipartite) (x y : V) : StronglyTame G x y

theorem stronglyTame_of_a_eq_zero_of_ne (hG : IsDRG G b c a)
    {x y : V} (_hxy : x ≠ y) (h0 : a (G.dist x y) = 0) : StronglyTame G x y

theorem stronglyTame_of_bipartite_of_ne (hG : IsDRG G b c a)
    (hbip : G.IsBipartite) {x y : V} (_hxy : x ≠ y) : StronglyTame G x y
```

Locations: `TQ/Main.lean:124`; `TQ/Bip.lean:43`, `:50`, `:55`. Thus every finite connected DRG pair with `a(dist x y)=0` is strongly tame in the encoded matching-and-cover sense; every finite connected bipartite DRG is strongly tame at every pair. The distinctness wrappers legitimately restrict the stronger all-pairs results.

Supporting statements audited in full:

- `TQ.L0_all_or_empty` (`TQ/Fidelity.lean:19`): under `a_d=0`, if `c_(d+1)>c_d`, both witness-defined zero layers equal the full outward layers; otherwise both are empty. The second branch is `c_(d+1)≤c_d`, not necessarily equality.
- `TQ.B1_full_regular` (`TQ/Fidelity.lean:58`): under `a_d=0` and `c_(d+1)≤c_d`, the residual candidate layers `plus \ L0` equal `plus` on both sides and the distance-`d+1` relation on those full candidate layers has degree `a_(d+1)` on both sides. It does **not** assert `Lp=plus`.
- `TQ.plus_empty_of_diameter` (`TQ/Fidelity.lean:72`): the explicit hypothesis `∀ u v, G.dist u v ≤ G.dist x y` forces both outward layers empty. This lemma does not need a DRG hypothesis.
- `TQ.K2_isDRG` (`TQ/Example.lean:10`): the complete graph on `Fin 2` has the displayed intersection functions. The same module proves bipartiteness and applies the corollary to vertices 0 and 1. This establishes satisfiable hypotheses, with only a diameter-one example.

`TQ.Tame` is degree equality plus three actual perfect matchings; `TQ.StronglyTame` additionally requires the minimum-cover condition on disjoint tagged copies. The transport-plan equivalence from the cited paper and the distance-transitive ⇒ distance-regular bridge are not formalized. Positive-`a_d` pair classes and external computational searches are outside this certificate. No novelty or priority claim is verified.

## 2. Toolchain, cache provenance, and clean state

Read `lean/lean-toolchain`, `lean/lakefile.lean`, and `lean/lake-manifest.json` at the verified head. Current pin: `leanprover/lean4:v4.35.0`. Observed executable output:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

The installed binary was invoked directly, avoiding implicit toolchain installation. Existing immutable dependency artifacts came from `/home/derekblair/lean-cache/mathlib-56a00585/packages/`. No Mathlib rebuild, cache download, or installation was performed. `Mathlib.olean` was present. For each of the nine manifest dependencies, `git -C <cache>/<package> rev-parse HEAD` returned exit 0 and exactly the locked revision:

| Package | Observed revision (equals manifest) |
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

The root repository overview's historical Lean 4.34.1 description was not used in place of the actual 4.35.0 pin.

Fresh-build driver: `python3 /tmp/math-verify-328/build.py`, exit **0**. Its substantive cleanup was executed before the first Lean invocation:

```python
suffixes = {'.olean', '.ilean', '.ir', '.c', '.o'}
for f in dossier.rglob('*'):
    if f.is_file() and (f.suffix in suffixes or
                       f.name.endswith(('.olean.private', '.olean.server'))):
        f.unlink()
if output.exists():
    shutil.rmtree(output)
(output / 'TQ').mkdir(parents=True)
```

Here `dossier` is the dossier directory and `output` is `/tmp/math-verify-328/olean`. Initial stale dossier artifact count was **0**; the fresh output directory was initially absent. Thus no dossier olean was reused. Only newly generated TQ objects and pinned cached dependencies were on the explicit `LEAN_PATH`; no historical worktree output was included. The source inventory was asserted to be exactly the seven modules below.

Disk floor: initial free bytes **1490850623488**, end-of-build free bytes **1490837852160**. The driver checked before each module and would stop below 110,000,000,000 bytes, conservatively above the 100 GB stop floor. Final report-time free bytes: **1490775334912**. The floor was never approached.

## 3. Exact fresh build commands and results

All commands below ran from:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-328/research/q92-drg-ad0-strongly-tame
```

Exact environment override, set in the child process only:

```sh
export LEAN_PATH=/tmp/math-verify-328/olean:/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/batteries/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Cli/.lake/build/lib/lean
```

Each command was run separately and sequentially; stdout and stderr were captured together in `/tmp/math-verify-328/<Module>.log`. The first six output streams are completely empty. `Audit.log` contains exactly the eight lines in §4. No warnings were emitted, and warnings were errors.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Defs.olean TQ/Defs.lean
```

Exit **0**; elapsed **11.99 s**.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Match.olean TQ/Match.lean
```

Exit **0**; elapsed **2.35 s**.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Main.olean TQ/Main.lean
```

Exit **0**; elapsed **2.75 s**.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Bip.olean TQ/Bip.lean
```

Exit **0**; elapsed **2.53 s**.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Fidelity.olean TQ/Fidelity.lean
```

Exit **0**; elapsed **2.63 s**.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Example.olean TQ/Example.lean
```

Exit **0**; elapsed **3.19 s**.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=true -o /tmp/math-verify-328/olean/TQ/Audit.olean TQ/Audit.lean
```

Exit **0**; elapsed **2.48 s**.

All seven dossier `.lean` files were included; no other dossier Lean files were omitted.

Forbidden-token command, run before the build:

```sh
rg -n -w 'sorry|admit|native_decide|axiom' /home/derekblair/projects/math/math-proofs/worktrees/math-verify-328/research/q92-drg-ad0-strongly-tame -g '*.lean'
```

Exit **1**, the documented no-match status; stdout and stderr empty. Counts: **sorry 0; admit 0; native_decide 0; axiom declarations 0**. This strict whole-word scan also excludes those tokens in comments. `#print axioms` is plural and is not an axiom declaration. There were no `sorry` build warnings.

Source integrity command, from the dossier: `sha256sum -c SHA256SUMS`, exit **0**. Full output:

```text
TQ/Audit.lean: OK
TQ/Bip.lean: OK
TQ/Defs.lean: OK
TQ/Example.lean: OK
TQ/Fidelity.lean: OK
TQ/Main.lean: OK
TQ/Match.lean: OK

```

## 4. Fresh axiom output (complete)

The freshly built `TQ/Audit.lean` contains `#print axioms` for all eight advertised principal/supporting targets. Its full output was:

```text
'TQ.stronglyTame_of_a_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.stronglyTame_of_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.L0_all_or_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.B1_full_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.plus_empty_of_diameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.K2_isDRG' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.stronglyTame_of_a_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'TQ.stronglyTame_of_bipartite_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]

```

All dependencies are among the allowed standard axioms `propext`, `Classical.choice`, `Quot.sound`; no custom axiom, `sorryAx`, or native-decide certificate appears.

## 5. Statement fidelity and qualifications

**Primary claims: PASS.** Direct source/prose inspection found no hidden matching premise, contradictory hypothesis, self-referential assumption, or weakened main conclusion. Layer membership is fixed before matchings are constructed. `HasPM` really asserts an edge-preserving bijection between finite sides. `IsMinVC` minimizes cardinality over actual tagged vertex covers.

The main argument proves the star layers empty, establishes constant degrees on the outward candidate relations, and invokes `hasPM_nonisolated`; that helper explicitly handles zero degree by empty supports and positive degree by Hall plus double counting. The final mixed-pair covering requirement is legitimately vacuous because each such pair would need a star-layer endpoint. Minimum covers themselves are still proved to exist by finiteness. The theorem as a whole is not rendered vacuous; `K₂` formally witnesses satisfiable hypotheses.

The external source was retrieved directly and its §§3–5 and §7.2 compared with `TQ/Defs.lean`: [Mijailovic–Petrache, arXiv:2612.06772v1](https://arxiv.org/html/2612.06772v1). The five layers, the removal of zero layers on both sides of Γ¹, Lemma 5.2 matching criterion, Definition 5.3 minimum-cover condition, and mixed-pair restriction agree for distinct vertices. This textual comparison is distinct from formally proving the transport equivalence.

**Auxiliary prose findings (existing files preserved; new paper states the precise versions):**

1. **Literal support overstatement:** `README.md:30`, `PROOF.md:33–36`, and comments at `TQ/Fidelity.lean:5` and `:57` call B¹ itself the graph on both full outward layers in the zero-`k` case. The proved statement only gives full residual *candidate* layers and their regular distance relation. If `a_(d+1)>0`, Γ¹ equals those full layers. If `a_(d+1)=0`, Γ¹ is empty even when outward layers are nonempty. For example, in the six-cycle with adjacent `x=0,y=1`, outward sides are `{5}` and `{2}`, `c₂−c₁=0`, `a₂=0`, and `dist(5,2)=3`; the candidate graph is zero-regular on nonempty sides, while B¹ has empty sides. The Lean main proof is correct and uses exactly that restriction (`TQ/Main.lean:155–159`). This auxiliary prose wording is not certified by the PASS verdict. The analogous B⁰ full-layer shorthand in `PROOF.md:18` is also understood as the candidate relation, with the actual support split correctly explained in its Steps 4–5.
2. **Singleton caveat:** `README.md:38–39` correctly states the same-vertex layer identities, but its `c₁−c₀=1` parenthetical needs a realized distance-one pair. In a connected one-vertex graph, `c₁` is unconstrained; all relevant layers are empty and the theorem still holds. The paper omits that unnecessary parenthetical.
3. **Unrealized distances:** `PROOF.md:49` says bipartiteness gives `a_d=0` for every `d`. In this encoding it gives zero at every realized distance, equivalently at every vertex pair. Beyond-diameter entries are unconstrained. The paper uses the exact restriction.
4. **Bibliography:** `README.md:7` initials the first author “M. Mijailovic.” The [arXiv record](https://arxiv.org/abs/2612.06772) identifies **Víctor Mijailovic** and **Mircea Petrache**. The new paper uses the correct names/title. The Chen–Liu reference is also confirmed against the [publisher record](https://www.sciencedirect.com/science/article/abs/pii/S0095895625001017), JCTB 178 (2026), 104–117, DOI 10.1016/j.jctb.2025.12.002; no separate novelty audit was undertaken.

Two independent read-only agents reviewed internal statement fidelity and external-source correspondence. The paper received an additional internal mathematical/source review. Their conclusions were checked against the actual sources and fresh logs; historical README PASS claims were not used as verification evidence. No PR review gate was imposed.

## 6. Paper build and rendering

Created `paper.tex` with author line **Derek Blair**, precise partial-scope abstract, theorem/corollary, definitions, faithful proof outline, boundary cases, Lean results, attribution, and the dossier's two scholarly references.

The declared `~/.local/bin/tectonic` symlink is broken. Investigation found an already installed bundled **Tectonic 0.17.0** at the path below, with the required TeX resources cached. `--only-cached` prevents downloads. No install or fallback PDF generator was needed.

Final successful compilation, from the worktree root:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-328/tex research/q92-drg-ad0-strongly-tame/paper.tex > /tmp/math-verify-328/tex-build.stdout 2>&1
```

Exit **0**. The initial drafting compile exited 1 for an undefined `\dotminus` macro; defining that local notation fixed it. Two subsequent draft builds exited 0, and final formatting changes removed all overfull boxes. The final compile above exited 0. Nonfatal host Fontconfig configuration warnings remain in engine stdout; the final TeX log has no overfull/underfull boxes, undefined references, missing-character warnings, or TeX errors. No system font configuration was changed.

Copy to requested dossier destination (exit **0**):

```sh
cp /tmp/math-verify-328/tex/paper.pdf research/q92-drg-ad0-strongly-tame/paper.pdf
```

Rendering command completed successfully and produced five PNG pages:

```sh
pdftoppm -scale-to 1500 -png research/q92-drg-ad0-strongly-tame/paper.pdf /tmp/math-verify-328/render/page
```

All five final pages were visually inspected: mathematical glyphs, author/title, equations, theorem statements, build table, axiom list, references, and page numbering are legible, with no clipped or overlapping material. `pdftotext -layout` also completed with exit **0** and its complete text was inspected. This is an actually rendered PDF, not merely a file-existence check.

`pdfinfo` exit **0**, full output:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 15:05:08 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           5
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       69559 bytes
Optimized:       no
PDF version:     1.5

```

- PDF path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-328/research/q92-drg-ad0-strongly-tame/paper.pdf`
- Pages: **5**
- Size: **69559 bytes**
- PDF SHA-256: `e1bd4ac2728e3e7671adbf94175a08b79ef8e9542d19ff709c5666d05b6ee1cf`
- TeX SHA-256: `a6e889be13c88af4919c699c57e9bb579e8190a1edf18ef02e404434851a5175`
- `sha256sum` exit **0**; final TeX-log issue scan exit **1** (no matches).

## 7. Files changed and handoff

Exactly three new files are left uncommitted in `research/q92-drg-ad0-strongly-tame/`:

- `paper.tex` — manuscript source.
- `paper.pdf` — compiled and visually checked five-page paper.
- `VERIFY-328.md` — this self-contained report.

All original tracked files, including the seven Lean sources, README, PROOF, AXIOMS, and SHA256SUMS, are unchanged. `git diff --exit-code` returned **0** before this report was written. Build products, raw logs, draft TeX logs, and rendered pages are only in `/tmp/math-verify-328/`; independent review notes are `/tmp/math-verify-328-fidelity.md`, `/tmp/math-verify-328-source-check.md`, and `/tmp/math-verify-328-pdf-runtime.md`. These temporary records are supplemental: the required conclusions, commands, output, and integrity data are embedded here for harvest.

**Handoff: PASS for the limited proved theorem/corollary and completed paper PDF. Q9.2 remains outside the proved scope.** The existing auxiliary wording findings are preserved explicitly above for the orchestrator. No commit/push/merge/comment action was taken.
