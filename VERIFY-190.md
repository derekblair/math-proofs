# PR #190 · Sharp strong-clique bound in graphs without fourteen-cycles

**PASS.** For every integer $\Delta\ge34$ the exact maximum is $13\Delta-78$. The proof is unconditional and applies already at $\Delta=26$. Both upper bound and attainment are checked. There are **no remaining headline obligations**.

[Paper](preprints/c14-sharp/paper.pdf) · [TeX](preprints/c14-sharp/paper.tex) · [Lean proof map](lean/docs/c14-sharp.md) · [Definitions](lean/MathProofs/C14Sharp/Statement.lean) · [Theorems](lean/MathProofs/C14Sharp/Main.lean) · [Audit](lean/C14SharpAudit.lean) · [Original claim](research/dossiers/c14-strong-clique/README.md)

## What the kernel checked

```lean
C14Sharp.sharp_from_34 (Δ : ℕ) (lo : 34 ≤ Δ) :
  IsGreatest (C14Sharp.sizes Δ) (13 * Δ - 78)
C14Sharp.sharp (Δ : ℕ) (lo : 26 ≤ Δ) :
  IsGreatest (C14Sharp.sizes Δ) (13 * Δ - 78)
```

The audit checks both types with `sizes` and `Strong` fully expanded. It also checks the numerical statements at 34 (364) and 26 (260). Only the degree threshold is a hypothesis of the maximum theorem. For $\Delta\ge26$ the natural-number subtraction in $13\Delta-78$ is exact.

* **Hosts.** The definition ranges over all finite orders, with a simple graph, degree at most $\Delta$ at each vertex, and no `Walk.IsCycle` of length fourteen. These are the ordinary simple cycles of the original claim. Chords are allowed in the forbidden cycle. The selected set consists of unordered host edges. A joining edge may be anywhere in the ambient graph. `strong_iff` proves the equivalence with distance at most two in the line graph.
* **Upper bound.** `C14Sharp.upper` applies the proved general bound `KGLow.c2kfree_strongClique_le_4k_sub_2` at $k=7$. There $4k-2=26$ and $(2k-1)(\Delta-k+1)=13\Delta-78$. The [general proof](lean/MathProofs/StrongCliqueBound/KGLow/Main.lean) discharges the density premise with [Woodall's theorem](lean/MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean). The matching bound, Tutte–Berge decomposition, component estimates, weighted cycle interpolation and subdivision are all checked inside the import graph. The original search program and its logs supply no premise and were not run.
* **Attainment.** [The construction](lean/MathProofs/C14Sharp/Witness.lean) has thirteen core vertices with $r$ private leaves per vertex. The exact maximum degree is $12+r$, and the exact edge count is $78+13r$ by the degree sum. The entire edge set is strong. A fourteen-cycle would inject fourteen vertices into the thirteen-element core. `C14Sharp.attains` uses $r=\Delta-12$ for every $\Delta\ge12$ independently of the upper theorem.
* **Combination.** `IsGreatest` supplies membership of the extremal size and the bound for every attainable size. In particular, the theorem does not require the host to have maximum degree exactly $\Delta$, to be connected, or to contain a specified matching.

## Provenance and integration

Incoming draft [#190](https://github.com/derekblair/math-proofs/pull/190) at `ced2a1c413b2380cfee0c2f8db20898e9bc1a659` supplied the construction and an upper argument from cap 34 using paper and exact computation. Merge `f1b323d77c0f5dffe7dee0c0b581af1fbe77478a` first incorporated master `1494dc769529f91c7a008440a52390bc0b898447` without conflicts. The original 8-file [research dossier](research/dossiers/c14-strong-clique/) has unchanged tree `cc700bfc0f258a4c317fc7c07d628aa80c977033`. All 7 recorded checksums match.

The verified Lean snapshot is `f8248472a02fc41c15c99a91fa213dfbfda866ea`. It adds the statement, witness, specialization and audit. The general `KGen` and `KGLow` modules and the [matching proof](lean/MathProofs/StrongCliqueMatching/Main.lean) are used unchanged from master. The paper, proof map and index are at `b498e7e4fed9c4d1796edb5a37e62a7c9f59e5ea`. All master entries and imports remain in place. The only index changes are two added lines in `CONTENTS.md` and three in `lean/Mathproofs.lean`.

## Fresh build, audit and replay

Verified on dominic, 15 December 2026 PST (16 December UTC). The run held an exclusive `flock` on `/tmp/dominic-lean-build.lock`, the Lean build lock of that machine, because `/tmp/math-lean-build.lock` does not exist there. The smallest recorded free-space sample on the root filesystem was 109,370,912,768 bytes, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on dominic. All nine of its dependency checkouts matched `lean/lake-manifest.json`. Only their library directories were on the initial `LEAN_PATH`. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `2702fbd383a5a1dee96ee49688a103b2f5a3fdfaab9754e7f815389555c0bb67`.
2. Copied the 50 local sources reachable from `MathProofs.C14Sharp`, the audit and the pin files into a fresh directory. Compiled from an empty local output tree in import order, prepending only that tree to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean` with paths relative to `lean/`. All 50 module logs were empty. Source, compile, object and audit module sets matched. Every copied input was compared byte for byte with the committed tree.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true C14SharpAudit.lean`. Build and audit passed from 07:34:20 to 07:36:55 UTC. All **19** explicit `#print axioms` queries returned exactly `[propext, Classical.choice, Quot.sound]`. The audit also ran `collectAxioms` on every project declaration, including private declarations, and rejected dependencies outside this list.
4. Ran `leanchecker --fresh -v MathProofs.C14Sharp` on the new objects. Kernel replay of the umbrella and its imports passed at 07:39:39 UTC, exit 0, after 2 minutes 43 seconds with peak resident memory 1.98 GB.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Existing `StrongCliqueMatching` | 7 | 554 | 437 |
| Existing `StrongCliqueBound.KGen` | 7 | 550 | 494 |
| Existing `StrongCliqueBound.KGLow` | 32 | 1,660 | 1,509 |
| `C14Sharp` including the umbrella | 4 | 53 | 41 |
| **Total** | **50** | **2,817** | **2,481** |

```text
modules=50 declarations=2817 theorems=2481 axioms=#[propext, Classical.choice, Quot.sound]
```

There were zero `sorry`, `admit`, `native_decide`, `unsafe` or custom `axiom` tokens in the proof graph, audit and added Lean lines. The verification changes pass `git diff --check` against the initial merge. Compared with master, the only whitespace diagnostic is the pre-existing trailing space in archived `check_sharp.js:138`. Preserving that file preserves its checksum.

## Paper

[Reproduction instructions](preprints/c14-sharp/README.md) give the pdfTeX build. TeX Live on dominic provides pdfTeX but neither a LaTeX format nor Tectonic. The paper is therefore plain TeX, with the page geometry, Latin Modern typeface and colors of the C₁₂ preprint. The lock was `/tmp/dominic-tex-build.lock`. Two fresh builds with `SOURCE_DATE_EPOCH=1797422400` and shell escape disabled produced identical four-page PDFs, also identical to the committed file. Poppler and MuPDF parsed and rendered every page without errors. All 13 fonts are embedded Type 1 subsets. The TeX logs record no errors and no overfull or underfull boxes. All four rendered pages were inspected.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/c14-sharp/paper.tex) | `76a6b390605cada889fdcd26274ea9610ba6f4b66572f912efb90ceba44a6e4d` |
| [paper.pdf](preprints/c14-sharp/paper.pdf) | `bf12f830ebf677cadad19552cce63bf7e272323d42158fec4d9cf714dd9ae273` |

## Scope

The incoming dossier leaves the caps below 34 open. The Lean theorem settles every cap from 26 onward. `attains` gives the lower bound $13\Delta-78$ at every cap from 12. This verification does not determine the maxima at caps 0 through 25, establish a least threshold, or certify the historical search counts. None of these statements is needed for the sharp bound from 34.
