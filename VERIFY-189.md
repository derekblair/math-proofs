# PR #189 · Sharp strong-clique bound in graphs without twelve-cycles

**PASS.** For every integer $\Delta\ge27$ the exact maximum is $11\Delta-55$. The proof is unconditional and applies already at $\Delta=22$. Both upper bound and attainment are checked. There are **no remaining headline obligations**.

[Paper](preprints/c12-sharp/paper.pdf) · [TeX](preprints/c12-sharp/paper.tex) · [Lean proof map](lean/docs/c12-sharp.md) · [Definitions](lean/MathProofs/C12Sharp/Statement.lean) · [Theorems](lean/MathProofs/C12Sharp/Main.lean) · [Audit](lean/C12SharpAudit.lean) · [Original claim](research/dossiers/c12-strong-clique/DEGREE27.md)

## What the kernel checked

```lean
C12Sharp.sharp_from_27 (Δ : ℕ) (lo : 27 ≤ Δ) :
  IsGreatest (C12Sharp.sizes Δ) (11 * Δ - 55)
C12Sharp.sharp (Δ : ℕ) (lo : 22 ≤ Δ) :
  IsGreatest (C12Sharp.sizes Δ) (11 * Δ - 55)
```

The audit checks the first type with `sizes` and `Strong` fully expanded. It also checks the numerical statements at 27 (242) and 22 (187). Only the degree threshold is a hypothesis of the maximum theorem.

* **Hosts.** The definition ranges over all finite orders, with a simple graph, degree at most $\Delta$ at each vertex, and no `Walk.IsCycle` of length twelve. Chords are allowed in the forbidden cycle. The selected set consists of unordered host edges. A joining edge may be anywhere in the ambient graph. `strong_iff` proves the equivalence with distance at most two in the line graph.
* **Upper bound.** `C12Sharp.upper` applies the proved general bound `KGLow.c2kfree_strongClique_le_4k_sub_2` at $k=6$. The [general proof](lean/MathProofs/StrongCliqueBound/KGLow/Main.lean) discharges the density premise with [Woodall's theorem](lean/MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean). The matching bound, Tutte–Berge decomposition, component estimates, weighted cycle interpolation and subdivision are all checked inside the import graph. The original search tables, programs and solver logs supply no premise.
* **Attainment.** [The construction](lean/MathProofs/C12Sharp/Witness.lean) has eleven core vertices with $r$ private leaves per vertex. The exact maximum degree is $10+r$, and the exact edge count is $55+11r$ by the degree sum. The entire edge set is strong. A twelve-cycle would inject twelve vertices into the eleven-element core. `C12Sharp.attains` uses $r=\Delta-10$ for every $\Delta\ge10$ independently of the upper theorem.
* **Combination.** `IsGreatest` supplies membership of the extremal size and the bound for every attainable size. In particular, the theorem does not require the host to have maximum degree exactly $\Delta$, to be connected, or to contain a specified matching.

## Provenance and integration

Incoming draft [#189](https://github.com/derekblair/math-proofs/pull/189) at `c44c494f05363ff064c6dcc77b178a882ce4882c` supplied the construction and an upper argument using paper and computation. Merge `15296c972949a69757a9eef2cd35e97d7e47f5d3` first incorporated master `a2c2aa55891db534cfbf7047acb494dabe74bf93`. The original 25-file [research dossier](research/dossiers/c12-strong-clique/) has unchanged tree `b5330be0cd69c0b1c4ec11bba5fc08943154b01a`. All 24 recorded checksums match.

The verified Lean snapshot is `4847230f17aa0a56116a902eca4ff6dc091e0b06`. It ports the necessary modules from [the general result on master](research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/) to the project pin and uses the existing [matching proof](lean/MathProofs/StrongCliqueMatching/Main.lean). The paper, proof map and index are at `1124e91319d42268d421a11a913315315f6fa603`. All master entries and imports remain in place. The only index changes are two added lines in `CONTENTS.md` and three in `lean/Mathproofs.lean`.

## Fresh build, audit and replay

Verified on bakkie, 15 December 2026 PST, under exclusive `flock` on `/tmp/math-lean-build.lock`. The smallest recorded free-space sample during compilation was 1,629,948,612,608 bytes, above the 100 GiB floor. No fetched scripts or hooks ran. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine cached dependency checkouts matched `lean/lake-manifest.json`. Only cached dependency library directories were on the initial `LEAN_PATH`.
2. Copied the 52 local sources reachable from `MathProofs.C12Sharp`, the audit and the pin files into a fresh directory. Compiled from an empty local output tree in import order, prepending only that tree to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean MODULE.lean` with paths relative to `lean/`. All 52 module logs were empty. Source, compile, object and audit module sets matched. Every copied input was compared byte for byte with the worktree.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true C12SharpAudit.lean`. Build and audit passed from 19:12:53 to 19:13:31. All **28** explicit `#print axioms` queries returned exactly `[propext, Classical.choice, Quot.sound]`. The audit also ran `collectAxioms` on every project declaration, including private declarations, and rejected dependencies outside this list.
4. Ran `leanchecker --fresh -v MathProofs.C12Sharp` on the new objects. Kernel replay of the umbrella and its imports passed at 19:15:24, exit 0.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Existing `StrongCliqueMatching` | 7 | 554 | 437 |
| `StrongCliqueBound.KGen` | 7 | 550 | 494 |
| `StrongCliqueBound.KGLow` | 32 | 1,660 | 1,509 |
| `C12Sharp` including the umbrella and small examples | 6 | 121 | 100 |
| **Total** | **52** | **2,885** | **2,540** |

```text
modules=52 declarations=2885 theorems=2540 axioms=#[propext, Classical.choice, Quot.sound]
```

There were zero `sorry`, `admit`, `native_decide`, `unsafe` or custom `axiom` tokens in the proof graph, audit and added Lean lines. The verification changes pass `git diff --check` against the initial merge. Compared with master, the only whitespace diagnostics are the three pre-existing spaces in archived `check_degree28.js:136`, `check_sharp.js:138` and `replay.js:227`. Preserving those files preserves their checksums.

## Paper

[Reproduction instructions](preprints/c12-sharp/README.md) give the cached Tectonic 0.17.0 build. Two fresh untrusted builds with `SOURCE_DATE_EPOCH=1797336000` produced identical four-page PDFs. Both passed `qpdf --check`. All 14 fonts are embedded. The host emitted Fontconfig configuration warnings, with no TeX overflow or missing glyphs. All four rendered pages were inspected.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/c12-sharp/paper.tex) | `b8cfb6cfff33d691d666ebafcddd57fa4217be0b69c6d33ef033d69c495f95d3` |
| [paper.pdf](preprints/c12-sharp/paper.pdf) | `eec573563794c3fd58fa06a6da7a5c00b6f2008c4394ef996e89d9c2595597be` |

## Separate low-degree claims

[Small.lean](lean/MathProofs/C12Sharp/Small.lean) proves exact maxima $0,1,5$ at caps $0,1,2$. [SmallWitnesses.lean](lean/MathProofs/C12Sharp/SmallWitnesses.lean) proves attainments of $10,20,27,33$ at caps $3,4,5,6$ by kernel reduction. The supplementary upper claims of $10,20,27$ at caps $3,4,5$ remain outside this formalization. This verification does not determine the maxima at caps $6$ through $21$, establish a least threshold, or certify the historical enumeration counts. None of these statements is needed for the sharp bound from 27.
