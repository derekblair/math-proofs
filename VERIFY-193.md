# PR #193 · Sharp strong-clique bound in graphs without sixteen-cycles

**PASS.** For every integer $\Delta\ge42$, the exact maximum size of a strong clique in a finite $C_{16}$-free simple graph of maximum degree at most $\Delta$ is $15\Delta-105$. The upper bound and the attaining hairy clique are both checked, unconditionally, for every such $\Delta$. The library proof in fact gives the same formula for every $\Delta\ge30$: it is the general even-cycle theorem [#192](VERIFY-192.md) at $k=8$, whose threshold $f(8)=4k-2$ is 30. There are **no remaining headline obligations**.

[Paper](preprints/c16-sharp/paper.pdf) · [TeX](preprints/c16-sharp/paper.tex) · [Lean proof map](lean/docs/c16-sharp.md) · [Entry module](lean/MathProofs/C16Sharp.lean) · [Audit](lean/C16SharpAudit.lean) · [Original claim](research/dossiers/c16-strong-clique/README.md)

## What the kernel checked

```lean
C16Sharp.sharp_from_42 (Δ : ℕ) (lo : 42 ≤ Δ) :
  IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105)

C16Sharp.sharp (Δ : ℕ) (lo : 30 ≤ Δ) :
  IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105)
```

The first statement is the headline of the incoming draft. The audit restates both with `EvenCycleSharp.sizes` and `EvenCycleSharp.Strong` fully expanded, so that the only names left are those of Mathlib. It also restates the upper bound alone in any finite vertex universe, records the lower-bound facts of the dossier's construction on the library's graph (exactly $105+15r$ edges, every degree at most $14+r$), and evaluates $f(8)=30$, $M(42)=525$, $M(30)=345$ and $M(1000)=14\,895$. Only the degree threshold is a hypothesis of the maximum theorems.

* **Hosts.** The definition ranges over all finite orders, with a simple graph, degree at most $\Delta$ at each vertex, and no `Walk.IsCycle` of length 16. In the pinned Mathlib this is a closed walk with distinct edges whose only repeated vertex is its starting point, so these are the ordinary simple cycles of the claim; chords are allowed. The selected set consists of unordered host edges and may omit edges of its host. A joining edge may be anywhere in the ambient graph.
* **Upper bound.** `C16Sharp.upper` is `EvenCycleSharp.upper` at $k=8$. The general theorem `KGLow.c2kfree_strongClique_le` holds from `KGLow.threshR1 k`, and `C16Sharp.threshR1_eight` evaluates this to 30 by `rfl`. The value $(2k-1)(\Delta-k+1)$ becomes $15\Delta-105$ by `C16Sharp.value`, which needs $8\le\Delta$: in natural-number subtraction the two forms differ at $\Delta=7$. The [general proof](lean/MathProofs/StrongCliqueBound/KGLow/Main.lean) and its ingredients are used unchanged from master. The dossier's paper cases and its search supply no premise.
* **Attainment.** `C16Sharp.attains` is `EvenCycleSharp.attains` at $k=8$: the hairy clique [of the general family](lean/MathProofs/EvenCycleSharp/Witness.lean) with fifteen core vertices and $\Delta-14$ private leaves, for every $\Delta\ge14$, independently of the upper theorem. The dossier's own Lean witness defines the same graph (below).
* **Combination.** `IsGreatest` supplies membership of the extremal size and the bound for every attainable size. The theorem does not require the host to have maximum degree exactly $\Delta$, to be connected, or to contain a specified matching. The stated threshold follows from the general one because $42\ge30$.

## Provenance and integration

Incoming draft [#193](https://github.com/derekblair/math-proofs/pull/193) at `b0aacc96d15a8d29a704102e452c16cda9247361` supplied the 12-file [research dossier](research/dossiers/c16-strong-clique/): a README stating the exact maximum $15\Delta-105$ for every $\Delta\ge42$, the cap-43 note it builds on, five search programs, two recorded logs, a replay script, a checksum list and a Lean 4.34.1 witness for the hairy $K_{15}$. The dossier states that its upper bound is paper plus exact computation and makes no claim of an optimal threshold or priority. The draft stood on a base 3,349 commits behind master.

Merge `5eae5807c0e4a0b8bbb35d720bfa3f33730e2733` has parents `b0aacc96d1` and master `c6814852d249540ce0d5895e2ce5fa1bcc43a6ce` (through #192). It resolved without conflicts: its tree `66cea8779142935b90c50335d6fe581b11d7496e` differs from the master tree `51bfacf0d855f9b4f8ee17e358dd4105d9722fe4` by exactly the twelve added dossier files. After the merge the branch is two commits ahead of master and none behind. Both parents are kept in full. The dossier has tree `b26aa0e710907e33c337de19d9b0013371e4e511`, before and after, and all 11 recorded checksums of its `SHA256SUMS` match. The dossier is kept unchanged as provenance. `git diff --check` from master to the merge reports one item, the trailing space already present in the archived `weighted-contacts16.js:67`; the file is preserved so that its checksum holds.

The verified Lean snapshot is `ead21f1fdfa0e7d7528007353f0957a8098099e9` (tree `f0384e85ebc9e37e4e0975566b9d7de4cb1a8428`). It adds the entry module `MathProofs/C16Sharp.lean` (43 lines; blob `d153be1a9cbc52d343b7112889176292235d9858`), the audit `C16SharpAudit.lean` (124 lines; blob `ce89713b8feb6c0543d9412e704be91b8fb5c853`), three lines in `lean/Mathproofs.lean`, the proof map `lean/docs/c16-sharp.md`, the preprint directory and two lines in `CONTENTS.md`. The family adds no definition and no witness: the seven `StrongCliqueMatching`, seven `KGen`, 32 `KGLow` and five `EvenCycleSharp` modules are used unchanged from master. All master entries and imports remain in place.

The later commit that adds this record changes only the preprint's date line, the search dates in its scope note, the preprint README, and adds this file. It touches no Lean source.

### The dossier's computation and witness, replayed

* **Exact search.** `node replay.cjs`, run from the dossier as archived from the verified commit with Node v24.24.0, exited 0 after 45 s. Its output is byte for byte the recorded `cap42-43-replay.log` (1,771 bytes, SHA-256 `d2df1122b6f90bc58e13e4cc7043aa45faeb8fbeb4708f81e49838ad07e0473a`, the recorded checksum). The script throws unless the weighted catalogue has the recorded sizes $1,1,2,4,11,34,156,1044,6150,4487,1155,313,45,15,2,1$ at orders 0 through 15, and unless the cap-42 totals are 59,957 deficit vectors, 6,384 contact searches and 113,880 search nodes, which it reached with no accepted assignment. The five programs were read before running: they compute only, with no file, network or process access beyond the replay script reading its siblings.
* **Witness file.** `C16HairyFifteenWitness.lean` (blob `42f1e48dc0e60e09a878ac63c5a481af737fde4229cada26dd9a8954ce0afd03`), written for Lean 4.34.1, compiles unchanged under this repository's toolchain with `lean --trust=0 -s 65536`: exit 0 in 9.0 s, with a peak resident size of 6.33 GiB while it evaluates that kernel computation. It reports the same three linter warnings and the same three axiom lines as the dossier's own record, and all three theorems `strong`, `c16_free` and `attains_lower` depend on `[propext, Classical.choice, Quot.sound]` only. The file contains `set_option maxHeartbeats 0` and one `decide +kernel`, which evaluates the cardinality 105 of a 225-element finite type in the kernel; it has no `sorry`, `admit`, `native_decide`, `unsafe` or `axiom` declaration.
* **Bridge to the library.** A scratch file, not committed, imported the compiled witness together with `MathProofs.EvenCycleSharp` and checked against the fresh objects of this pass: the vertex type of the dossier's graph is `EvenCycleSharp.Hairy.V 15 r` by `rfl`; the adjacency and the edge set agree with `EvenCycleSharp.Hairy.graph 15 r`; the graph has exactly $105+15r$ edges; with `r=\Delta-14$ that is $15\Delta-105$ for $\Delta\ge15$; and together with the dossier's own three facts the graph puts $15\Delta-105$ in `EvenCycleSharp.sizes 8 Δ`. Exit 0; standard axioms only.

None of these replays supplies a premise. They establish that the dossier says of its construction and its search what it claims.

## Fresh build, audit and replay

Verified on nibbles, 17 December 2026 PST. Each compiler start waited for an exclusive `flock` on `/tmp/math-lean-build.lock`, which another lane was using for part of the run, and also required at least 5 GiB of available memory and the 100 GiB disk floor. The smallest free-space sample was 239,296,487,424 bytes. The lane's systemd scope sets no memory limit, so the bound is what was measured: the largest peak resident size of a library compile was 2.05 GiB. Build outputs went to session scratch under the project workshop, since this lane cannot write to `/tmp`. No fetched scripts or hooks ran, and no fetched Lean source was compiled. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on this machine. All nine dependency checkouts matched `lean/lake-manifest.json` revision for revision with clean tracked files. Only their library directories were on the search path. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`.
2. `git archive` of the verified commit went into an empty directory. The 52 local sources reachable from `MathProofs.C16Sharp`, the audit and the three pin files were copied from it into a second empty directory, and each of the 56 files was compared by git blob identifier with the verified commit. Compiled from an empty output tree in import order, prepending only that tree to the search path. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. The run passed from 04:08:56 to 04:16:39 PST. The 52 compiles took 103.7 s of compile time, 231 s of wall time including 126 s of lock waits; the longest was 5.05 s. All 52 module logs were empty.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true C16SharpAudit.lean`. Exit 0 in 0.99 s. All **18** explicit `#print axioms` queries are standard: 16 exactly `[propext, Classical.choice, Quot.sound]`, `C16Sharp.value` the pair `[propext, Quot.sound]`, and `C16Sharp.threshR1_eight` none. The audit also ran `collectAxioms` on every project declaration, private ones included, and rejected dependencies outside the standard list.
4. Ran `leanchecker --fresh -v MathProofs.C16Sharp` on the new objects. This replays every constant of the entry module and its whole import closure into an empty kernel environment. Exit 0 after 3 min 38 s with peak resident memory 1.89 GiB.
5. As a negative control, `leanchecker MathProofs.C16Sharp.Missing` exited 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Existing `StrongCliqueMatching` | 7 | 554 | 437 |
| Existing `StrongCliqueBound.KGen` | 7 | 550 | 494 |
| Existing `StrongCliqueBound.KGLow` | 32 | 1,660 | 1,509 |
| Existing `EvenCycleSharp` including the umbrella and selection | 5 | 113 | 100 |
| `C16Sharp` | 1 | 11 | 11 |
| **Total** | **52** | **2,888** | **2,551** |

```text
modules=52 declarations=2888 theorems=2551 axioms=#[propext, Classical.choice, Quot.sound]
```

A word scan of the 52 sources and the audit found zero `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The word occurs in the audit only in `#print axioms` lines and one error-message string. `git diff --check` over the changes of this pass reports nothing; from master to the branch head its only item is the archived trailing space named above.

## Paper

[Reproduction instructions](preprints/c16-sharp/README.md) give the build. The machine has no TeX Live; the paper was built with the installed Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle, with shell escape unavailable and no network. As a control of the setup, the same procedure rebuilt the committed five-page paper of #192 byte for byte. Two fresh builds of this paper with `SOURCE_DATE_EPOCH=1797552000` produced identical five-page PDFs, also identical to the committed file, and a second run of the README procedure from the committed directory reproduced them again. The TeX log records no errors, no warnings and no overfull or underfull boxes. All 20 fonts are embedded Type 1 subsets. Poppler parsed and rendered every page, Ghostscript accepted the file, and all five pages were inspected. The hairy $K_{15}$ at cap 30 draws 105 core edges and 240 leaf edges.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/c16-sharp/paper.tex) | `045a9b890529c25dd5b7f57e089dffc56a264437434dfaccb1197795177c92cb` |
| [paper.pdf](preprints/c16-sharp/paper.pdf) | `2967a93de9355c08f6afe033d37ecc8c3585750a295f86a2ac45f9fa92a0b21b` |

## Novelty and prior work

Google was queried first through a live browser, headless Chrome, on 16 December 2026 PST from 22:19 to 22:24: ten queries combining "strong clique" with the forbidden cycle ("C16-free", "16-cycle", "sixteen-cycle", "C16", "without sixteen-cycles"), with the values ("15Δ-105" in three spellings, "(2k-1)(Δ-k+1)"), with "forbidden cycles", "even cycle" and "even cycles", with the names of the conjecture's authors, with "hairy clique", and with "large degree", "proved" and "Lean". All ten returned results pages. The first request of the formula query was answered by the automated-traffic check and succeeded when repeated three minutes later. The screenshots, page text and extracted links are in the session scratch.

The quoted search for the claim reported no matching document; Google then relaxed the quotes. The searches for "sixteen-cycle", "16-cycle" or "C16" with "strong clique" returned one result, the conjecture's source. The formula with "strong clique" returned no mathematics. The remaining queries surfaced the two anchor papers through arXiv, Elsevier, Wiley, HAL, ADS, Semantic Scholar and ResearchGate, the 2018 thesis of Cames van Batenburg and the survey of Cranston, and unrelated uses of the words. No result states the sixteen-cycle bound, or the general even-cycle bound with its exact constant, as a theorem.

The primary sources were then read directly.

* Conjecture 7 of Cames van Batenburg, Kang and Pirot ([arXiv:1903.06087](https://arxiv.org/abs/1903.06087), Indag. Math. 31 (2020) 64–82, doi:10.1016/j.indag.2019.09.003) was read verbatim: for a $C_{2k}$-free graph $G$ with $\Delta_G=\Delta$, $\omega_2'(G)\le(2k-1)(\Delta-k+1)$, sharp for $\Delta\ge2k-2$ by the hairy clique of order $2k-1$. Their Theorem 8 gives $3(\Delta-1)$ for $C_4$-free graphs with $\Delta\ge4$, $10k^2(\Delta-1)$ for $C_{2k}$-free graphs with $k\ge3$, and $(2k-1)(\Delta-1)+2$ when $C_{2k}$, $C_{2k+1}$ and $C_{2k+2}$ are all forbidden.
* Cho, Choi, Kim and Park ([arXiv:2003.10139](https://arxiv.org/abs/2003.10139), published as *The strong clique index of a graph with forbidden cycles*, J. Graph Theory 98 (2021) 326–341, doi:10.1002/jgt.22700) state the exact constant as the conjecture and prove $\omega_S(G)\le(2k-1)\Delta(G)+(2k-1)^2$ for every $C_{2k}$-free graph with $k\ge3$ and $\Delta(G)\ge1$. They prove the bipartite conjecture in a stronger form. Both abstracts were read from the arXiv record, and both publication records were confirmed in Crossref.
* Cranston's survey ([arXiv:2210.05915](https://arxiv.org/abs/2210.05915), Electron. J. Combin. (2026), #DS25) restates the conjecture, for $\Delta\ge\max\{4,2k-2\}$, and records the previous item as proving it up to an additive constant.
* The boundary claim is false: the [one-chord family](preprints/even-cycle-strong-clique/paper.pdf) (PR #171, VERIFY-171) beats it at $\Delta=2k-2$ by $k-2$ for every $k\ge3$, and that is Lean-checked.

The arXiv record was swept on the same night: "strong clique" returns nine papers, "strong clique number" three, "strong clique" with "even cycle" one, with "forbidden cycle" two, and with "16-cycle", "sixteen-cycle" or "C16" none. By title and abstract none treats the $C_{2k}$-free bound. The two 2026 preprints, [Kumar–Mohar–Pragada](https://arxiv.org/abs/2607.02698) and [Lu–Qiao–Ying–Song](https://arxiv.org/abs/2611.38638), bound the strong clique number of all graphs or multigraphs by a constant times $\Delta^2$.

No priority is claimed. The result is the large-degree resolution of the corrected Conjecture 7 at $k=8$ with a machine-checked proof.

## Scope

The thresholds are sufficient, not proved optimal. The maxima at caps 0 through 29 are outside the theorem; the construction gives $15\Delta-105$ at every cap from 14, and at cap 14 the true maximum is larger. The dossier's own threshold of 42 is superseded by 30 in the library and is not shown to be optimal by either argument. The dossier's paper cases were not re-proved in this pass; its computation is `[COMPUTED]`, not certified by the Lean kernel, and is not used. The equality classification of extremal hosts is not addressed.

## Reproduction

From the verified commit, in a fresh directory holding the 52 sources, the audit and the pin files, with `OUT` empty and `DEPS` the colon-separated library directories of the pinned dependencies:

```bash
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
export PATH="$TC/bin:$PATH"
while read -r m; do
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  flock /tmp/math-lean-build.lock \
    env LEAN_PATH="$OUT:$DEPS" lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . \
    -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "${m//.//}.lean" < /dev/null
done < modules.txt   # the 52 dotted module names in import order
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$OUT:$DEPS" lean --trust=0 -s 65536 -DwarningAsError=true C16SharpAudit.lean
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$TC/lib/lean:$OUT:$DEPS" leanchecker --fresh -v MathProofs.C16Sharp
```

`modules.txt` is the list of [VERIFY-192.md](VERIFY-192.md) with `MathProofs.C16Sharp` appended: the 51 modules of the even-cycle family in the order given there, then the new entry module. The dossier replays are `node replay.cjs` inside `research/dossiers/c16-strong-clique`, and

```bash
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$DEPS" lean --trust=0 -s 65536 -R . -o Witness.olean \
  research/dossiers/c16-strong-clique/C16HairyFifteenWitness.lean
```

from the repository root, which prints the three axiom lines.
