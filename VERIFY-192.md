# PR #192 · Sharp strong-clique bound for every forbidden even cycle at large degree

**PASS.** For every integer $k\ge4$ and every
$\Delta\ge7(k-1)-\max(1,\lfloor(k-1)/100\rfloor)$, the exact maximum size of a
strong clique in a finite $C_{2k}$-free simple graph of maximum degree at most
$\Delta$ is $(2k-1)(\Delta-k+1)=(2k-1)\Delta-\binom{2k-1}{2}$. The upper bound
and the attaining hairy clique are both checked, unconditionally, for every
such $k$ and $\Delta$. The library proof in fact gives the same formula for
every $k\ge3$ from the lower general threshold $f(k)$, which is $4k-2$ for
$k\le9$ and $\lfloor22k/5\rfloor-4$ for $k\ge10$. There are **no remaining
headline obligations**.

[Paper](preprints/even-cycle-sharp/paper.pdf) · [TeX](preprints/even-cycle-sharp/paper.tex) · [Lean proof map](lean/docs/even-cycle-sharp.md) · [Definitions](lean/MathProofs/EvenCycleSharp/Statement.lean) · [Theorems](lean/MathProofs/EvenCycleSharp/Main.lean) · [Audit](lean/EvenCycleSharpAudit.lean) · [Original claim](research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/README.md)

## What the kernel checked

```lean
EvenCycleSharp.sharp_hundred (k Δ : ℕ) (hk : 4 ≤ k)
    (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
  IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1))

EvenCycleSharp.sharp_hundred_sub (k Δ : ℕ) (hk : 4 ≤ k)
    (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
  IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * Δ - (2 * k - 1).choose 2)

EvenCycleSharp.sharp (k Δ : ℕ) (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) :
  IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1))
```

The headline of the incoming draft is the first statement, with the value
written as in the second. The audit restates both with `sizes` and `Strong`
fully expanded, and restates every other threshold stated in the dossier:
$7K-1$, $8K$ and the original quadratic cutoff for $k\ge3$; the square-root
cutoff $\max(1,\lfloor\lfloor\sqrt K\rfloor/80\rfloor)$ and the
denominators 256 and 100 for $k\ge4$; the denominators 56, 2, 31 and 48 and
the numerators $(2K-17)/6$ and $(2K-7)/8$ for $K\ge200$; and the denominators
$51K/100$ and $131K/250$ for $K\ge1000$, where $K=k-1$. It evaluates
$f(4)=14$, $f(1001)=4400$, $M_4(14)=77$, $M_4(20)=119$ and
$M_{1001}(6477)=10\,959\,477$. Only the degree threshold is a hypothesis of
the maximum theorems.

* **Hosts.** The definition ranges over all finite orders, with a simple graph, degree at most $\Delta$ at each vertex, and no `Walk.IsCycle` of length $2k$. In the pinned Mathlib this is a closed walk with distinct edges whose only repeated vertex is its starting point, so these are the ordinary simple cycles of the claim; chords are allowed. The selected set consists of unordered host edges and may omit edges of its host. A joining edge may be anywhere in the ambient graph. `strong_iff` proves the equivalence with distance at most two in the line graph, in both directions.
* **Upper bound.** `EvenCycleSharp.upper` applies the general theorem `KGLow.c2kfree_strongClique_le` at arbitrary $k\ge3$. The [general proof](lean/MathProofs/StrongCliqueBound/KGLow/Main.lean) discharges its density premise with [Woodall's theorem](lean/MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean). The matching cap, the Tutte–Berge decomposition, the component estimates, the valid-prefix refutation, the weighted cycle interpolation and the subdivision are all checked inside the import graph. `threshold_le_six` proves $f(k)\le6(k-1)$, and the headline threshold is at least $6(k-1)$ because $k-1\ge\max(1,\lfloor(k-1)/100\rfloor)$. The general threshold specializes to the thresholds of the verified twelve-cycle and fourteen-cycle records, 22 at $k=6$ and 26 at $k=7$. The dossier's search programs, logs and written cutoffs supply no premise.
* **Attainment.** [The construction](lean/MathProofs/EvenCycleSharp/Witness.lean) has $n=2k-1$ core vertices with $r=\Delta-(n-1)$ private leaves per vertex. The exact core degree is $n-1+r=\Delta$ and the leaf degree one; the exact edge count $\binom n2+nr=n(\Delta-k+1)$ follows from the degree sum. The entire edge set is strong. A $2k$-cycle would inject $2k$ vertices into the $2k-1$ element core, since a leaf has only one neighbor. `attains` works for every $k\ge2$ and $\Delta\ge2k-2$, independently of the upper theorem.
* **Combination.** `IsGreatest` supplies membership of the extremal size and the bound for every attainable size. The theorem does not require the host to have maximum degree exactly $\Delta$, to be connected, or to contain a specified matching. `value_add` proves the two value forms agree whenever $k\le\Delta$, which the thresholds imply.
* **Selection form.** [Selection](lean/MathProofs/EvenCycleSharp/Selection.lean) proves the additive bound $|E(H)|+\binom{2k-1}{2}\le(2k-1)\Delta$ for a strong selection subgraph $H\le G$ in the headline and denominator-56 ranges, and the additive identity $|E(G)|+\binom n2=n\Delta$ for the hairy clique. These are the names and statements of the dossier's own final theorems, `strong_clique_upper_hundred` and `strong_clique_attainment_hundred`.

## Provenance and integration

Incoming draft [#192](https://github.com/derekblair/math-proofs/pull/192) at `c29b019932e4da44a5e2d6073d08965bb798c3bd` supplied the research dossier only: 323 files under `research/dossiers/even-cycle-strong-clique/sharp-all-large-degree`, among them 125 Lean files of 16,050 lines that the dossier replays as concatenated streams, 81 replay scripts, 84 logs and the written cutoff notes. The dossier has tree `12f8ca906c2969d0124855c35fd601baf116a3c2`, and all 278 recorded checksums of its `SHA256SUMS` match.

Merge `1e726f282bb1df9304d05d33e02b7db54584cf94` incorporated master `f981c9505d` (through #186) without conflicts and was already on the branch. The merge left the branch 98 commits ahead of master and none behind, and master has not moved since. Both parents are kept in full.

This pass received uncommitted work in the worktree: the library modules, the audit, the proof map, a catalogue entry, an import line, and drafts of a paper and of this record. Every proof of the five library modules and of the audit was checked line by line against the definitions of the pinned Mathlib and against the general proof, and the Lean files were kept byte for byte. The paper draft was corrected and rebuilt: Woodall's bound was written with a symbol that the paper also used for $2k-1$; the description of the small-deficit branch misstated the forced inequality, which is twice the number of nonedges exceeding $(2k-1-m)(m-1)$ on a set of $m$ vertices; the large-deficit difference was written as independent of $\Delta$; the reference data were completed; and the $C_4$ theorem of [1] was added for context. The section labels of the proof map now follow the paper, and one phrase of the catalogue entry was tightened. The preprint README is new.

The verified commit is `a103219002e8f15a8895ec1c254f2809b3d1ff41` (tree `bdee233c190513a1da7b6def39993f0fb90364c3`). It adds the statement, witness, main theorems, selection form, umbrella, audit and proof map under `lean/`, the preprint directory, two lines in `CONTENTS.md` and three in `lean/Mathproofs.lean`. The family directory has tree `ab26519989459be45cf40e80ab50e8e2d30a8e4d` and the preprint directory tree `6f4ba4acfb32843cd68783bbe6855afa13c63cfb`. The seven `StrongCliqueMatching`, seven `KGen` and 32 `KGLow` modules are used unchanged from master. All master entries and imports remain in place. The later commit that adds this record changes only this file.

## Fresh build, audit and replay

Verified on nibbles, 16 December 2026 PST, inside this lane's systemd scope with `MemoryHigh` 3 GiB and `MemoryMax` 4 GiB. Each compiler start waited for an exclusive `flock` on `/tmp/math-lean-build.lock`, which other lanes were using, and also required at least 5 GiB of available memory and the 100 GiB disk floor. The smallest free-space sample was 257,792,569,344 bytes. Build outputs went to session scratch. No fetched scripts or hooks ran, and no fetched Lean source was compiled. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on this machine. All nine dependency checkouts matched `lean/lake-manifest.json` revision for revision with clean tracked files. Only their library directories were on the search path. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`.
2. `git archive` of the verified commit went into an empty directory. The 51 local sources reachable from `MathProofs.EvenCycleSharp`, the audit and the three pin files were copied from it into a second empty directory and compared byte for byte with the archive. Compiled from an empty output tree in import order, prepending only that tree to the search path. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. Build and audit passed from 18:00:52 to 18:06:08 PST. The 52 compiles took 133.0 s in total; the longest was 6.37 s. All 51 module logs were empty; the audit log holds only its expected output. The largest peak resident size of a compile was 2.06 GiB.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true EvenCycleSharpAudit.lean`. Exit 0 in 1.2 s. All **34** explicit `#print axioms` queries returned only standard axioms: 32 exactly `[propext, Classical.choice, Quot.sound]`, and `threshold_le_six` and `hundred_degree_ge` the pair `[propext, Quot.sound]`. The audit also ran `collectAxioms` on every project declaration, private ones included, and rejected dependencies outside this list.
4. Ran `leanchecker --fresh -v MathProofs.EvenCycleSharp` on the new objects. This replays every constant of the umbrella and its whole import closure into an empty kernel environment. Exit 0 after 2 min 38 s with peak resident memory 1.90 GiB.
5. As a negative control, `leanchecker MathProofs.EvenCycleSharp.Missing` failed with `Could not find any oleans`.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Existing `StrongCliqueMatching` | 7 | 554 | 437 |
| Existing `StrongCliqueBound.KGen` | 7 | 550 | 494 |
| Existing `StrongCliqueBound.KGLow` | 32 | 1,660 | 1,509 |
| `EvenCycleSharp` including the umbrella and selection | 5 | 113 | 100 |
| **Total** | **51** | **2,877** | **2,540** |

```text
modules=51 declarations=2877 theorems=2540 axioms=#[propext, Classical.choice, Quot.sound]
```

A word scan of the 52 sources found zero `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The only occurrence of that word in the audit is the text of an error message. `git diff --check` against the merge is clean. As a control of the build itself, an earlier run of the same script without the search path failed on the first module that imports Mathlib.

## Paper

[Reproduction instructions](preprints/even-cycle-sharp/README.md) give the build. The machine has no TeX Live; the paper was built with the installed Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle, with shell escape unavailable and no network. Two fresh builds with `SOURCE_DATE_EPOCH=1797465600` produced identical five-page PDFs, also identical to the committed file. A second run of the README procedure from the committed directory reproduced them again. The TeX log records no errors, no warnings and no overfull or underfull boxes. All 22 fonts are embedded Type 1 subsets. Poppler parsed and rendered every page, Ghostscript accepted the file, and all five pages were inspected. The hairy $K_7$ at cap 20 draws 21 core edges and 98 leaf edges.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/even-cycle-sharp/paper.tex) | `fa69d731e7a655bc822c4c4b6e8334426f2e7f6bff3b6c6845b9358223b272b1` |
| [paper.pdf](preprints/even-cycle-sharp/paper.pdf) | `011948aee574d98df08bd9d3e1ea57ca694721de3aa09b7d41915c3f8e4068fd` |

## Novelty and prior work

Google was queried first through a live browser, headless Chrome, on 16 December 2026: six queries combining "strong clique" with "forbidden cycles", "$C_{2k}$-free", "even cycles", the formula, the names of the conjecture's authors and "hairy clique". All six returned results pages. One request of the third query was answered by the automated-traffic check and succeeded when repeated. The screenshots, page text and extracted links are in the session scratch. The queries surfaced the two anchor papers and no work stating the even-cycle bound with its exact constant. A formula search for "(2k-1)(Δ-k+1)" returned no result.

The primary sources were then read directly.

* Conjecture 7 of Cames van Batenburg, Kang and Pirot ([arXiv:1903.06087](https://arxiv.org/abs/1903.06087), Indag. Math. 31 (2020) 64–82, doi:10.1016/j.indag.2019.09.003) was read verbatim: for a $C_{2k}$-free graph $G$ with $\Delta_G=\Delta$, $\omega_2'(G)\le(2k-1)(\Delta-k+1)$, sharp for $\Delta\ge2k-2$ by the hairy clique. Their Theorem 8 gives $3(\Delta-1)$ for $C_4$-free graphs with $\Delta\ge4$, $10k^2(\Delta-1)$ for $C_{2k}$-free graphs with $k\ge3$, and $(2k-1)(\Delta-1)+2$ when $C_{2k}$, $C_{2k+1}$ and $C_{2k+2}$ are all forbidden.
* The boundary claim is false: the [one-chord family](preprints/even-cycle-strong-clique/paper.pdf) (PR #171, VERIFY-171) beats it at $\Delta=2k-2$ by $k-2$ for every $k\ge3$, and that is Lean-checked.
* Cho, Choi, Kim and Park ([arXiv:2003.10139](https://arxiv.org/abs/2003.10139), published as *The strong clique index of a graph with forbidden cycles*, J. Graph Theory 98 (2021) 326–341, doi:10.1002/jgt.22700) state the exact constant as the conjecture and prove $\omega_S(G)\le(2k-1)\Delta(G)+(2k-1)^2$ for every $C_{2k}$-free graph with $k\ge3$ and $\Delta(G)\ge1$. They prove the bipartite conjecture in a stronger form. Both abstracts were read from the arXiv record, and both publication records were confirmed in Crossref.
* The arXiv record was swept on the same day: "strong clique" returns nine papers, "strong clique number" three, "strong clique" with "even cycle" one, and with "forbidden cycle" two. The citation lists of the two anchor papers in OpenAlex and Semantic Scholar name ten distinct works. The arXiv abstracts of six were read, the other four are recorded by title. By title and abstract none treats the $C_{2k}$-free bound: they concern strong edge-coloring, line subgraphs of bounded diameter, squares of graphs and the general quadratic problem. The two 2026 preprints, [Kumar–Mohar–Pragada](https://arxiv.org/abs/2607.02698) and [Lu–Qiao–Ying–Song](https://arxiv.org/abs/2611.38638), bound the strong clique number of all graphs or multigraphs by a constant times $\Delta^2$.

No priority is claimed. The result is a large-degree resolution of the corrected Conjecture 7 with a machine-checked proof.

## Scope

The thresholds are sufficient, not proved optimal. The equality classification of extremal hosts remains a written dossier result. The case $k=3$ has a separate, stronger Lean proof giving $5\Delta-10$ from $\Delta\ge5$ in the [six-cycle record](VERIFY-177.md); the general threshold gives it from $\Delta=10$. Caps below the stated ranges are outside the theorem.

The dossier's own concatenated Lean replay was not compiled in this pass. A word scan of its 125 files found no `sorry`, `admit`, `native_decide` or `unsafe`, no `axiom` declaration, and no `#eval`, `initialize`, `extern`, `implemented_by`, macro or elaborator declaration. Its recorded checksums match. Its recorded replays were made with Lean 4.34.1 and an older Mathlib, not the toolchain of this repository, and the claims it makes are established here by the library proof instead. The dossier's written cutoffs after the Lean-verified denominator 56, from denominator 48 down to $6.476K$, are not Lean-checked in the dossier; the library theorem covers each of their stated thresholds.

## Reproduction

From the verified commit, in a fresh directory holding the 51 sources, the audit and the pin files, with `OUT` empty and `DEPS` the colon-separated library directories of the pinned dependencies:

```bash
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
export PATH="$TC/bin:$PATH"
while read -r m; do
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  flock /tmp/math-lean-build.lock \
    env LEAN_PATH="$OUT:$DEPS" lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . \
    -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "${m//.//}.lean" < /dev/null
done < modules.txt   # the 51 dotted module names in import order
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$OUT:$DEPS" lean --trust=0 -s 65536 -DwarningAsError=true EvenCycleSharpAudit.lean
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$TC/lib/lean:$OUT:$DEPS" leanchecker --fresh -v MathProofs.EvenCycleSharp
```

`modules.txt` holds the 51 dotted module names. The order used was the following; any order that respects the imports works.

```text
MathProofs.StrongCliqueMatching.Basic
MathProofs.EvenCycleSharp.Statement
MathProofs.EvenCycleSharp.Witness
MathProofs.StrongCliqueMatching.Special
MathProofs.StrongCliqueMatching.PathLemma
MathProofs.StrongCliqueMatching.Transversals
MathProofs.StrongCliqueMatching.Cycle
MathProofs.StrongCliqueMatching.AlternatingPath
MathProofs.StrongCliqueMatching.Main
MathProofs.StrongCliqueBound.KGen.Defs
MathProofs.StrongCliqueBound.KGLow.CliquePaddedWoodall_Core
MathProofs.StrongCliqueBound.KGen.TutteBergeEasy
MathProofs.StrongCliqueBound.KGen.TutteBerge
MathProofs.StrongCliqueBound.KGen.UnifiedAccounting
MathProofs.StrongCliqueBound.KGLow.No3T_Compl
MathProofs.StrongCliqueBound.KGLow.Staircase_Arith
MathProofs.StrongCliqueBound.KGLow.No3T_Accounting
MathProofs.StrongCliqueBound.KGLow.CliquePaddedWoodall
MathProofs.StrongCliqueBound.KGLow.LargeT_CPW
MathProofs.StrongCliqueBound.KGLow.Staircase_Case2a
MathProofs.StrongCliqueBound.KGLow.Step5Bipartite_Sharp
MathProofs.StrongCliqueBound.KGen.CycleInterp_Perm
MathProofs.StrongCliqueBound.KGen.CycleInterp_Main
MathProofs.StrongCliqueBound.KGLow.Staircase_Expand
MathProofs.StrongCliqueBound.KGLow.Staircase_Realize
MathProofs.StrongCliqueBound.KGen.HamAvg
MathProofs.StrongCliqueBound.KGLow.Staircase_Ham
MathProofs.StrongCliqueBound.KGLow.Staircase_Case2b
MathProofs.StrongCliqueBound.KGLow.Staircase_Case2Lower
MathProofs.StrongCliqueBound.KGLow.Staircase_Case2
MathProofs.StrongCliqueBound.KGLow.Staircase_Refute
MathProofs.StrongCliqueBound.KGLow.Main_Parametric
MathProofs.StrongCliqueBound.KGLow.Woodall_List
MathProofs.StrongCliqueBound.KGLow.Woodall_BondyPred
MathProofs.StrongCliqueBound.KGLow.Woodall_Bondy
MathProofs.StrongCliqueBound.KGLow.Woodall_Path
MathProofs.StrongCliqueBound.KGLow.Woodall_Gaps
MathProofs.StrongCliqueBound.KGLow.Woodall_ExtDeg
MathProofs.StrongCliqueBound.KGLow.Woodall_WeakPancyclic
MathProofs.StrongCliqueBound.KGLow.Woodall_OpenSeg
MathProofs.StrongCliqueBound.KGLow.Woodall_VineCore
MathProofs.StrongCliqueBound.KGLow.Woodall_VineExist
MathProofs.StrongCliqueBound.KGLow.Woodall_VineMin
MathProofs.StrongCliqueBound.KGLow.Woodall_VineAlt
MathProofs.StrongCliqueBound.KGLow.Woodall_Vine
MathProofs.StrongCliqueBound.KGLow.Woodall_Dirac
MathProofs.StrongCliqueBound.KGLow.Woodall_Thm4
MathProofs.StrongCliqueBound.KGLow.Main
MathProofs.EvenCycleSharp.Main
MathProofs.EvenCycleSharp.Selection
MathProofs.EvenCycleSharp
```
