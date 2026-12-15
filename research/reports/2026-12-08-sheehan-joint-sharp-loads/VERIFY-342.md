# Verification of math-proofs PR #342

**Verdict: PASS at the verified finite-checkpoint Lean proof + paper PDF bar.** The sole dossier Lean file freshly builds under the repository pin, all six theorems are axiom-free, the prohibited-construct and Lean-warning counts are zero, and the six-page paper PDF compiles and renders correctly. **This PASS does not certify an end-to-end Lean proof of the global weighted-load theorem:** its disclosed graph-gluing and atom-interpretation steps remain prose.

## Identity and scope

- Verified date: 2026-12-09 (UTC).
- PR head: `7b82cdb1b725b4a4b050d1113ff93788a653c46c` (expected short head `7b82cdb1`).
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-342`.
- Dossier: `research/reports/2026-12-08-sheehan-joint-sharp-loads/`.
- Inputs read: repository README, dossier README and the entire `SharpLoadsFixture.lean`. There is no dossier PROOF file. The README contains the construction and written proof.

The informal result (README line 7) is the existence of a 16-regular graph with a specified Hamilton cycle C on 384 vertices such that, for every removed root rho, some coordinate b simultaneously has

\[
\Lambda_0(b)=15\alpha^{15},\qquad
\Lambda_1(b)=30\beta\alpha^{14}.
\]

These are sums over **distinct atomic specifications**, with weights `alpha^|Z| beta^|R|`, in Liu--Liu--Ning's construction. Their source fixes alpha = 29/40 and beta = 14/40; the counting identities also hold symbolically for positive weights. This is a sharpness example for the two separate coordinate-load estimates. It is not a counterexample to Sheehan's conjecture and does not prove failure of the full Harris event-product criterion. The graph has a second Hamilton cycle.

**The actual Lean scope is a finite checkpoint.** It verifies local graphs, exhaustive local closure lists, root-routing arithmetic and two individual green edges. The global graph gluing, the bridge from closures to minimal-transversal atoms, weighted loads, and the assembled graph-existence theorem remain written arguments. README line 27 already discloses this. No full Lean formalization of the weighted-load theorem is certified here.

## Exact Lean statements

Every declaration below is in namespace `SheehanLoadFixture`. There are no theorem arguments or hypotheses and no other theorem declarations in the dossier.

| Declaration | Exact conclusion | Source line |
| --- | --- | ---: |
| `even_graph` | `graphOK 0 = true` | 67 |
| `odd_graph` | `graphOK 1 = true` | 68 |
| `even_atoms` | `zeroOK 0 = true ∧ oneOK 0 = true` | 69 |
| `odd_atoms` | `zeroOK 1 = true ∧ oneOK 1 = true` | 70 |
| `all_roots_route` | `routeOK = true` | 71 |
| `second_cycle_green_edges` | `green 0 4 6 = true ∧ green 0 5 7 = true` | 73 |

`graphOK p` exhausts the 96 local vertices and checks degree 14, absence of loops, symmetry, and disjointness from consecutive-label red edges. `zeroOK p` checks exactly 15 distinct closed-neighborhood rows containing the target, each of size 15 entirely on target parity. `oneOK p` checks exactly 30 rows containing a red neighbor of the target, with distinct B projections of size 14 avoiding the target, and A part exactly one of the two neighboring singleton sets. `routeOK` checks every root in `List.range 384` has a block in `List.range 4` of opposite parity outside the root's block. The last theorem checks the two edges used by the prose's swap of cycle labels 5 and 6; it does not state a Hamilton-cycle theorem.

## Fresh build and exact toolchain

The current pin is `lean/lean-toolchain`: `leanprover/lean4:v4.35.0`. The installed compiler readback was:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

The dossier and root README mention Lean 4.34.1. That is historical documentation, not the current pin. This fresh verification used the current 4.35.0 pin and succeeded without source changes. No 4.34.1 replay is being claimed as work of this lane.

The complete dossier inventory contains one Lean file, `SharpLoadsFixture.lean`. Before compilation, a Python `Path.rglob('*')` sweep of the dossier removed any file whose name contained `.olean` or whose suffix was `.ilean`. The candidate list was empty, so there were no stale module artifacts to remove. The new output went to a newly created temporary directory, not a pre-existing module cache. Cleanup and build wrapper exit code: **0**.

The only import is `Lean.Elab.Tactic.Omega`, supplied by the pinned Lean toolchain. No Mathlib module was imported or rebuilt; no Lake dependency fetch, package installation, or Mathlib cache rebuild was needed.

Exact compiler invocation, with working directory set to the dossier:

```sh
/home/derekblair/.elan/bin/lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o /tmp/math-verify-342.W9mJom/SharpLoadsFixture.olean SharpLoadsFixture.lean
```

Compiler exit code: **0**. Start: 2026-12-09T21:29:18.889099+00:00. Finish: 2026-12-09T21:29:27.763217+00:00. Warning count: **0**. The build produced the fresh `SharpLoadsFixture.olean` in the temporary directory and printed all six axiom reports directly from the source's `#print axioms` commands.

Readback command `/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version` also exited **0**.

The build volume initially had 1,493,736,841,216 free bytes; immediately after the Lean build it had 1,493,722,091,520 free bytes. It remained far above the 100 GB stop floor.

## Prohibited constructs and warnings

Exact source scan, from the worktree root:

```sh
rg -n -w 'sorry|admit|native_decide|axiom' research/reports/2026-12-08-sheehan-joint-sharp-loads -g '*.lean'
```

Exit code **1**, empty stdout and stderr: ripgrep found no matches. Counts: `sorry` **0**, `admit` **0**, `native_decide` **0**, `axiom` declarations **0**. There are therefore no offending file:line locations. The `#print axioms` commands use the distinct plural token `axioms` and are not declarations.

Exact build-log scan:

```sh
rg -n -i 'warning|sorry|admit|native_decide|error' /tmp/math-verify-342.W9mJom/lean-build.log
```

Exit code **1**, empty stdout and stderr. The build also used `-DwarningAsError=true` and `--trust=0`.

## Full axiom output

All six main theorems were audited; none depends on any axiom, including none of the permitted standard axioms `propext`, `Classical.choice`, `Quot.sound`.

```text
'SheehanLoadFixture.even_graph' does not depend on any axioms
'SheehanLoadFixture.odd_graph' does not depend on any axioms
'SheehanLoadFixture.even_atoms' does not depend on any axioms
'SheehanLoadFixture.odd_atoms' does not depend on any axioms
'SheehanLoadFixture.all_roots_route' does not depend on any axioms
'SheehanLoadFixture.second_cycle_green_edges' does not depend on any axioms
```

## Statement fidelity and proof boundaries

The source definitions implement the README's two local gadgets faithfully. The first B component is K16 minus its opposite-index matching. The two remaining B components delete a 14-cycle and the edge between the two extras, and attach the specified A vertex to the first 14 vertices. The remaining 46 A vertices use cyclic distances at most 7 or at least 39, exactly the seventh power of a 46-cycle.

The Boolean lists are substantive finite checks, not vacuous universals: their domains are the explicit nonempty lists of 96 vertices, 384 roots and four blocks. No contradictory hypothesis or simplifying assumption is supplied. Because the closure lists and B projections are filters of the increasing `List.range 96`, distinct lists correspond to distinct underlying sets.

The formal statements are strictly narrower than the headline weighted-load existence result. This is a disclosed checkpoint boundary, not a new weakening introduced by this verification. In particular:

- Lean checks local consecutive red edges, not the global cyclic red graph. The prose completes the argument: green edges stay within blocks, so the red edges across block boundaries cannot overlap them. Translating by 96 preserves parity, and two red neighbors plus green degree 14 give degree 16.
- `all_roots_route` supplies the arithmetic block choice; its connection to the global bipartition is written. The chosen block avoids the root and targets the opposite parity. In the odd gadget, local A vertex 0 has a red neighbor in the preceding block. That neighbor is B-parity and cannot be the removed A-parity root, so the required red pair survives.
- `zeroOK` checks closed neighborhoods, not weighted atoms. The prose observes that all 15 neighborhoods have empty A part, hence the unique minimal transversal is empty. Their distinct B sets produce exactly 15 zero-at-b specifications.
- `oneOK` checks closure rows and distinct B projections, not minimal transversals. In the prose, a minimal transversal containing b must have a constraint containing b, so its closure contains one of b's two red neighbors x. Each enumerated closure has A part `{x}`. Its single pair constraint has the unique minimal transversal containing b equal to `{b}`. Its B set avoids b. The 30 distinct B projections therefore give exactly 30 one-at-b specifications. No other closure can contribute either kind of specification.
- `second_cycle_green_edges` proves only the edges 4--6 and 5--7. The written cycle obtained by swapping labels 5 and 6 uses these edges, preserves every vertex exactly once, and gives a second Hamilton cycle.

The formalization contains no global graph type, Hamilton-cycle predicate, minimal-transversal predicate, atomic-event construction, weights, or coordinate-load definition. These omissions are explicitly reflected in the paper. No claim of a kernel proof of those bridges, failure of the full event-product criterion, or mathematical priority is made.

The cited source was checked directly: Haiyang Liu, Xu Liu and Bo Ning, *Every r-regular Hamiltonian graph with r≥17 contains a second Hamilton cycle*, arXiv:2611.06985v1, submitted 4 November 2026. [Section 3.2](https://arxiv.org/html/2611.06985v1#S3.SS2) defines `Z_D = D ∩ B`, the red-neighbor-pair constraints for `D ∩ A`, minimal transversals avoiding `Z_D`, and the family of distinct specifications. Equation (2.1) defines the two loads; Lemma 3.6 provides their separate estimates. The source's later numerical inequalities concern k≥17; this dossier realizes the counting expressions at k=15 and does not extend those inequalities. The dossier's interpretation agrees with these definitions.

## Paper and PDF validation

The paper is a mathematical preprint titled *Simultaneous Sharp Coordinate Loads at Degree Sixteen*, with author line **Derek Blair**. It contains an exact-scope abstract, the prose-supported global theorem, the construction and proof, all six formal conclusions, Lean verification results and limits, and the cited Liu--Liu--Ning reference.

- PDF: `research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf`
- Absolute PDF path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-342/research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf`
- Pages: **6**, US Letter (612 × 792 points).
- File size: **76,294 bytes**.
- PDF SHA-256: `30091188f810b47b98082dd24dc50c47d9c0f6ab34fd8f4c7b7906e2681366ec`.
- TeX SHA-256: `23a9338342c36f24950153d9ede6d68168eb40dbcf11f07a94db34c1b9fb9b7d`.

The PATH Tectonic link was stale, but an already-installed **Tectonic 0.17.0** was found in the Codex runtime. Its `--version` and `--help` commands both succeeded. Compilation used **only cached resources**, with no installations or downloads. Intermediate TeX files were directed to `/tmp`; after successful compilation Python `shutil.copy2` copied the resulting PDF to the dossier.

Exact compiler command (dossier working directory):

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-342.W9mJom/tex /home/derekblair/projects/math/math-proofs/worktrees/math-verify-342/research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.tex
```

Compilation attempts, all using that same command:

| Attempt | Exit code | Outcome |
| --- | ---: | --- |
| Initial draft | 1 | Default TU Latin Modern font `lmroman17-regular` unavailable in the existing cache; no PDF generated. |
| Cached-font correction | 0 | Added T1 font encoding and `lmodern`, both already cached. PDF generated; one long output path caused an overfull box. |
| Final layout correction | 0 | Made that path breakable with `\path`; final PDF generated with no LaTeX warnings, overfull/underfull boxes, undefined references or missing-character diagnostics. |

The final successful compile finished at `2026-12-09T21:32:08.983463+00:00`. The engine's stderr still contained 90 **Fontconfig configuration diagnostics** about existing system font configuration constants/attributes; these are distinct from the clean Lean build and the final clean LaTeX log. The final PDF uses the cached Latin Modern fonts and all six rendered pages were inspected successfully. No system font configuration was changed.

Exact final LaTeX diagnostic scan:

```sh
rg -n '^LaTeX Warning:|^Package .* Warning:|^(Over|Under)full|Missing character:|^!' /tmp/math-verify-342.W9mJom/tex/paper.log
```

Exit code **1**, no matches. A broad search for the word `warning` would also find the benign package-description text for `infwarerr`, which is not a diagnostic.

PDF verification commands and exits:

```sh
pdfinfo /home/derekblair/projects/math/math-proofs/worktrees/math-verify-342/research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf
# exit 0; Pages: 6, File size: 76294 bytes, Author: Derek Blair
stat -c %s /home/derekblair/projects/math/math-proofs/worktrees/math-verify-342/research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf
# exit 0; 76294
sha256sum /home/derekblair/projects/math/math-proofs/worktrees/math-verify-342/research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf /home/derekblair/projects/math/math-proofs/worktrees/math-verify-342/research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.tex
# exit 0; hashes recorded above
pdftotext -layout research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf /tmp/math-verify-342.W9mJom/paper.txt
# exit 0
pdftoppm -r 100 -png research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf /tmp/math-verify-342.W9mJom/page
# exit 0; six PNG page renders
```

All six final PNGs, `page-1.png` through `page-6.png`, were visually inspected. The title and author, mathematical symbols, theorem statements, code excerpts, references and page numbering render legibly. No clipping, overlap, missing glyphs or broken references were observed. Final observed free space on the build volume: **1,493,690,892,288 bytes**.


## Evidence and files changed

The original dossier inputs are unchanged:

- `SharpLoadsFixture.lean` SHA-256: `b99b64b95d3ee748673bde1e715a55b90fa3a1d02ff16a21536d3e6b72f49403`.
- `README.md` SHA-256: `5fde19ab4f5ed603935ba378b0d40f18ad7b26a06b663cf912f3b2b9f2bc61ba`.
- Full fresh-build log SHA-256: `cb57321de1868da79771f0a26eca7b6c51ede4e5cf2a33d39c11ab3819e1e03b`.
- Fresh Lean object SHA-256: `033dd465b79c1c28f9f81b0c3cf2eb5797519def111c3a3ede7b3c0667856067`.

Temporary build objects, transcripts, structured exit records and page renders are under `/tmp/math-verify-342.W9mJom/`. All essential results and full axiom output are reproduced here so the verdict does not depend on retaining `/tmp`.

The only worktree additions are:

1. `research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.tex`
2. `research/reports/2026-12-08-sheehan-joint-sharp-loads/paper.pdf`
3. `research/reports/2026-12-08-sheehan-joint-sharp-loads/VERIFY-342.md`

All changes are left uncommitted and unstaged. No branch switch, commit, push, pull request operation, or external comment was made.
