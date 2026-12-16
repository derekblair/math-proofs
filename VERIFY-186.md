# PR #186 · Five prescribed circuits with a spanning-tree complement

**PASS.** [Theorem 1](preprints/prescribed-cdc/paper.pdf) holds in Lean as `PrescribedCDC.main`, with no hypothesis beyond the graph conditions. The last finite obligation, `Register.tailClosed = true`, now has a kernel proof from a certificate of 5,230 chunks. A fresh trust-zero build compiled all 125 family modules and the audit. The kernel replayed every module. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There are **no remaining headline obligations**.

[Source](preprints/prescribed-cdc/paper.tex) · [Lean statement](lean/MathProofs/PrescribedCDC.lean) · [Proof map](lean/docs/prescribed-cdc.md) · [Audit](lean/PrescribedCDCAudit.lean) · [Data](lean/MathProofs/PrescribedCDC/rows.txt) · [Certificate](lean/MathProofs/PrescribedCDC/tail.txt) · [Replay](research/prescribed-cdc-register/)

## Claim and scope

The [original claim](research/prescribed-cdc-robust-five/PROOF.md) concerns a finite cyclically four-edge-connected cubic graph, exactly five vertex-disjoint prescribed circuits and a spanning tree left by deleting their edges. The Lean interface uses `SimpleGraph`. It quantifies over all finite vertex types and all such partitions. A cyclic cut is a Boolean bipartition with a cycle on each shore. The size threshold is four. There is no bound on tree depth, order or circuit length.

`PrescribedCDC.main` has the same graph hypotheses as `PrescribedCDC.of_register` and concludes both of the following.

1. A nowhere-zero Klein-four flow on the contraction. The function is given on surviving tree incidences, symmetric on their endpoints, with zero sum at each uncontracted vertex and at each circuit as a whole. This representation retains loops and parallel surviving edges.
2. A five-cycle double cover. Each of the five edge indicators is even, every edge has total multiplicity two, and the fifth indicator is exactly the prescribed union. The proof derives the cycle orders, leaf labels and even extension internally.

Neither the general conjecture nor the six-mark follow-up material is asserted. The register here retains pair-period profiles and uses no four-mark solver. The conditional forms `of_tail`, `of_closure`, `of_residual`, `of_register`, `of_relative_check` and `of_checked_table` remain available.

## The thin-join certificate

[Tail](lean/MathProofs/PrescribedCDC/Tail.lean) defines `tailClosed` as the decision of the diagonal and the strict upper triangle of [`Register.JoinTest`](lean/MathProofs/PrescribedCDC/Closure.lean) on the 53,304 non-seed entries. For a pair `a,b` of thin representatives with at most 256 points in total that fails the sufficient [width test](lean/MathProofs/PrescribedCDC/Fullness.lean), it asserts for **each** relative permutation `e`

```lean
(a.join (b.act e)).points = Finset.univ ∨
  Represents Register.rows (a.join (b.act e))
```

A witness for the second alternative must occur in the register. After relabelling, its points must equal the exact two-orientation product and its bounds must dominate the fork on all 32 masks. The [external count](research/prescribed-cdc-register/README.md#counting-the-remaining-tests) gives 715,692,000 relative orders.

[tail.txt](lean/MathProofs/PrescribedCDC/tail.txt) sorts the 4,038 thin non-seed rows by size and then position. For each left row it gives the end of its window of partners and its chunks. A chunk tests one left row against a range of partners in blocks of 64, in all 120 relative orders at once. Of the 5,230 chunks, 3,593 are cheap: a subset of the translations already makes every product full. The other 1,637 are exact and carry 62,072 runs naming 621,626 witnesses. The generator found 118,972,303 non-full products. This equals the count of the earlier independent C++ replay.

| Lean module | Role |
|---|---|
| [TailProgram](lean/MathProofs/PrescribedCDC/TailProgram.lean) | Tests a chunk and the windows using only recursors and natural-number operations |
| [TailVerify](lean/MathProofs/PrescribedCDC/TailVerify.lean), [TailFacts](lean/MathProofs/PrescribedCDC/TailFacts.lean) | Check the 352 transposed columns against the register, all 352 grid entries against the moved columns, the table sizes, the sort order and the coverage of every window |
| [TailChecks](lean/MathProofs/PrescribedCDC/TailChecks/) | Decide all 5,230 chunks in 1,931 declarations, in 43 independent modules joined by `All` |
| [TailLanes](lean/MathProofs/PrescribedCDC/TailLanes.lean) | Proves that the 120 relabelling tables are distinct and so cover every permutation |
| [TailSound](lean/MathProofs/PrescribedCDC/TailSound.lean) | Proves `Facts.tail_closed`: data facts, windows and passing chunks imply `tailClosed = true` |
| [TailClosed](lean/MathProofs/PrescribedCDC/TailClosed.lean) | Proves `Register.tail_closed` and `Register.accepted_true`. Then `PrescribedCDC.main` is `of_tail Register.tail_closed` |

A non-full slot is matched by the witness moved with the run's relabelling, including all 32 bounds. A pair outside the window has total size above 256 because the sizes are sorted. Exchange of operands covers the other order. The checked windows start at the first thin row. That row is register position 0, a two-point entry. A first draft of the generator skipped it, treating it as the seed leaf. Proving the field lemmas for the seed in Lean showed that position 0 is not the seed. The generator and the window check were corrected before the certificate was regenerated.

Two encoding choices keep each check inside the memory of one kernel decision. Each chunk module sets `Elab.async false`, because Lean 4.35 otherwise elaborates its declarations in parallel and their memory adds up. Four point-grid checks took 3.5 GB together in parallel and 2.1 GB in sequence. The joins name every argument of `batch_append`. With implicit arguments the elaborator met `?n + ?m = k`, unfolded `batch` and began to run the checks itself.

## What the kernel now proves

**Terminal contact.** [`Register.terminal`](lean/MathProofs/PrescribedCDC/Closure.lean) proves `a.Pass b` for any two entries of `orbit rows`. A compatible pair intersects or has the exceptional rich/thin sizes. It does not assume closure. For the tail, the [certificate](lean/MathProofs/PrescribedCDC/contact.txt) is a monotone formula with 24,410 leaf occurrences and 24,409 binary operations. The left interpretation holds for every stored tail row. Its dual holds for all 120 permutations of every tail row. Induction in [ContactProof](lean/MathProofs/PrescribedCDC/ContactProof.lean) descends to one common leaf, giving a shared point, a low cut, or the size gap. [Seed](lean/MathProofs/PrescribedCDC/Seed.lean) and the proved first pair supply the leaf cases.

[ContactCheck](lean/MathProofs/PrescribedCDC/ContactCheck.lean) verifies the 352 columns of the transposed data against the original 209 packed blocks. [ContactFields](lean/MathProofs/PrescribedCDC/ContactFields.lean) proves that each register entry has a live position and recovers its points and cut costs. The size flags apply only at three small and five large positions. Their cardinalities are proved by kernel decision. No assertion of the search program is trusted.

**Leaf products.** [`Register.Packed.leaf_joins`](lean/MathProofs/PrescribedCDC/LeafCheck.lean) covers all five marks against every thin tail representative. The [witness sheet](lean/MathProofs/PrescribedCDC/leaf.txt) gives 20,190 comparisons in 644 batches. [LeafSlots](lean/MathProofs/PrescribedCDC/LeafSlots.lean) proves that each live witness position denotes a real entry. [LeafProduct](lean/MathProofs/PrescribedCDC/LeafProduct.lean) checks the two inverse images of each output point and four cost thresholds on every mask. [LeafCoverage](lean/MathProofs/PrescribedCDC/LeafCoverage.lean) proves that any partner omitted for a mark must contain a full line.

**Thin products.** [`Register.tail_closed`](lean/MathProofs/PrescribedCDC/TailClosed.lean) proves `tailClosed = true` as described above. With the terminal and leaf theorems, `Register.accepted_true` proves the original register equality.

| Stage | Externally counted relative orders |
|---|---:|
| Original `accepted` after the seed pair and size shortcuts | 30,083,865,240 |
| Earlier `residual` after symmetry and contact and fullness tests | 838,927,590 |
| Terminal tests within `residual`, proved | 130,650,360 |
| Of those, orders also requiring a thin join | 7,434,960 |
| Leaf joins, proved | 20,190 |
| Non-seed thin joins in `tailClosed`, proved | 715,692,000 |

The overlap is counted once in `residual`. The Lean theorems hold irrespective of the external counts.

## Fresh local verification

Verified on nibbles on 16 December 2026 PST, inside this lane's systemd scope with `MemoryHigh` 3 GiB and `MemoryMax` 4 GiB. Each module was compiled under an exclusive `flock` on `/tmp/math-lean-build.lock`. The lock was taken per module, so other lanes could build between modules. Their runs held it for 12 minutes of the build and 31 minutes of the replay. Before each module the script also required at least 6 GiB of available memory and 3 GiB of free shared swap, and checked the 100 GiB disk floor. The smallest free-space sample was 297,331,216,384 bytes. Build outputs went to session scratch. No fetched scripts or hooks ran. Local verification was independent of GitHub Actions.

1. **Provenance.** The [PR](https://github.com/derekblair/math-proofs/pull/186) branch began this pass at `0c403c70d47843a3892bd591c04957d3df05d9e6`. Merge `12a84a7746593210b2382580ea0cee6dacc36f13` incorporated master `b7622164213055638ac43ca57889c26d41ce7f3c` through #190 and was pushed first. The two files changed on both sides, `CONTENTS.md` and `lean/Mathproofs.lean`, keep every line from both parents. Commit `63775fb5715c35a220c37906e3d98d4b903bbf72` adds the tail proof. `git archive` of its tree `7d6fe2a052fd0667f3d46efc419efead60e7254f` went into an empty directory. The family directory has Git tree `e7c19b446db10d05ea1b26c789283318c669f06c`. The later commit that adds this record changes only this file and the preprint directory, so the archive holds every Lean and research input of the pushed head.
2. **Toolchain.** Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) from elan and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing checkout whose nine dependency checkouts matched `lean/lake-manifest.json` with clean tracked files. Only their library directories followed the empty output tree on `LEAN_PATH`. The SHA-256 list of all 9,049 dependency `.olean` files had digest `4aa497c04cadf6856c122e8cff3fabe03946cadbb71108cacef609cdd77ae11d` before and after the run.
3. **Build.** From 08:42:49 to 09:35:42 the script compiled all 125 family modules in an import-respecting order with the chunk modules last, then the audit. Each call was `lean -R . --trust=0 -DwarningAsError=true -o OUT/MODULE.olean MODULE.lean`. Every module printed nothing, except the audit.
4. **Audit.** All 69 named `#print axioms` checks report a subset of `[propext, Classical.choice, Quot.sound]`. `PrescribedCDC.main`, `Register.tail_closed` and `Register.accepted_true` use all three. The traversal of every declaration in the 125 modules printed `MODULES=125 DECLARATIONS=6262 THEOREMS=5390` and `AXIOMS=3 [Classical.choice, Quot.sound, propext] NONSTANDARD=0`.
5. **Replay.** From 09:36:34 to 10:43:43, under the same lock and memory gate, a separate `lean` process for each module ran `replayFromImports` on the fresh outputs. It checked every declaration of the module again in the kernel, against the environment of its imports. All 125 modules replayed in build order with no output. Before the loop, `leanchecker MathProofs.PrescribedCDC.Missing` failed with `Could not find any oleans for: MathProofs.PrescribedCDC.Missing`. A watchdog would have stopped either run if the lane's swap passed 2.5 GB. The peaks were 1.63 GB in the build and 1.55 GB in the replay, both during `ContactCheck`.

| Modules | Count | Declarations | Theorems | Build | Replay | Largest peak RSS, build / replay |
|---|---:|---:|---:|---:|---:|---:|
| Earlier family, including the umbrella | 62 | 1,296 | 858 | 1,371 s | 629 s | 4.94 / 4.75 GB (`ContactCheck`) |
| Tail theory and data, new | 19 | 1,058 | 624 | 111 s | 50 s | 2.98 / 3.32 GB (`TailLanes`) |
| `TailChecks`, 43 parts and `All`, new | 44 | 3,908 | 3,908 | 990 s | 1,460 s | 3.13 / 3.59 GB (`Part42`) |
| **Total** | **125** | **6,262** | **5,390** | **2,473 s** | **2,139 s** | |

`ContactCheck` took 1,109 s to build and 419 s to replay. The chunk parts took 12 to 55 s each to build and 13 to 124 s to replay. Peak RSS counts the mapped `.olean` files. `ContactCheck` was the only module to swap.

| Check | Result |
|---|---|
| Word scan for `sorry`, `admit`, `native_decide` | 0 hits in the 125 family sources, audit, repository umbrella and Lake configuration |
| Fresh family build and audit | All 125 modules plus the audit compiled with `--trust=0 -DwarningAsError=true` |
| Named `#print axioms` | 69 checks, including `Register.terminal`, `Register.Packed.leaf_joins`, `Register.tail_closed`, `Register.accepted_true` and `PrescribedCDC.main` |
| Full module audit | 6,262 declarations, of which 5,390 have theorem information, including generated declarations |
| Axiom union | 3 standard axioms, `propext`, `Classical.choice`, `Quot.sound`. No local or nonstandard axioms |
| Negative replay control | A missing submodule failed to resolve |
| Kernel replay | All 125 modules, one process each, no output, 2,139 s in total |

The umbrella import is registered in [Mathproofs.lean](lean/Mathproofs.lean). The fresh build scope is this proof family and its audit. It excludes unrelated umbrella modules and the original historical research experiments. The 376 historical Lean files under `research/prescribed-cdc-*` remain unchanged. They contain 40 occurrences of `native_decide` in 16 files, including the earlier closure and terminal experiments. None is imported by the integrated family.

## Reproduction

From a fresh archive, in `lean/`, use an empty output path `OUT` and set `DEPS` to the colon-separated library directories of the pinned dependencies. The loop below is the order used. Any order that respects the imports works, and the 43 chunk modules are independent of each other. The audit traverses every constant in each family module and rejects any unapproved dependency found by `collectAxioms`.

```bash
set -eu
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
export PATH="$TC/bin:$PATH" LEAN_PATH="$OUT:$DEPS"
build() {
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  mkdir -p "$(dirname "$OUT/$1.olean")"
  flock /tmp/math-lean-build.lock \
    lean -R . --trust=0 -DwarningAsError=true -o "$OUT/$1.olean" "$1.lean" < /dev/null
}
for m in CircuitPrefix CircuitRoutingChart CircuitIndex CoverAlgebra CutSemantics Encode \
  FluxSemantics FundamentalEven GraphCoverLift ParityBridge FivePaletteSemantics TailGrid \
  TailGridFacts TailSyntax TailData TailOps TailBits TailBounds TailMatch TailMove \
  TailProgram TailBatch TailVerify TailChunk TailFacts TreeEdgeIncidence TreeOrientation \
  TreeBranching ShapeLeaves FlowOnTree CutOnTree QuotientFlowLift Tripod ClosureBridge \
  AmbientCatalogue RichPropagation FiveTerminalBridge Finite RobustGraphLift \
  PhysicalCutCount CubicCutLift SolverLift PhysicalMarkFlux ChartCoverAssembly \
  CubicTreeDecomposition CubicChartSolver ChartFromOrder Transport Orbits Reduction Register \
  Stability Contact Fullness Seed Screening Packing ContactSyntax ContactData ContactEval \
  ContactCheck ContactFields ContactProof Closure LeafGroups LeafInverse LeafSlots \
  LeafProduct LeafCoverage LeafData LeafCheck Tail TailIndex TailLanes TailRows TailSound \
  WalkCycleIndex UnindexedCubicCover Prescription \
  $(seq -f 'TailChecks/Part%02g' 0 42) TailChecks/All TailClosed
do
  build "MathProofs/PrescribedCDC/$m"
done
build MathProofs/PrescribedCDC
build PrescribedCDCAudit
```

`leanchecker MathProofs.PrescribedCDC` would replay all 125 modules at once, one task each, which needs far more memory than a 4 GiB lane. The replay therefore calls `replayFromImports` from the toolchain's `LeanChecker` module for one module at a time. That is the function `leanchecker` runs for each module.

```bash
export LEAN_PATH="$TC/lib/lean:$OUT:$DEPS"
if leanchecker MathProofs.PrescribedCDC.Missing; then exit 1; fi
for m in $(cat modules.txt); do   # the 125 dotted module names, in build order
  printf 'import LeanChecker\nopen Lean\nunsafe def go : IO Unit := do\n  initSearchPath (← findSysroot)\n  replayFromImports `%s\n#eval go\n' "$m" > one.lean
  flock /tmp/math-lean-build.lock lean one.lean < /dev/null
done
```

## External evidence

The [C++20 generator and verifier](research/prescribed-cdc-register/README.md) were compiled separately with GCC 16.2.1 at `-O3 -march=native -Wall -Wextra -pedantic -Werror`. Regeneration matched the register byte for byte. The independent reader checked 53,305 representatives (4,039 thin), 5,391,401 distinct labelled images and five leaves. It tested both operand orders. It skipped only the dense size range before examining 24,277,470,756 of 287,388,630,305 pairs. Of 1,349,502,915 thin joins, 166,016,410 needed a lookup and bound comparison. Of 996,120,245 disjoint pairs, just 27 passed the cut filter. All 27 fell in the numerical gap proved safe by `separated_pair`. There were zero failures. The two earlier certificate generators reproduced the contact and leaf files byte for byte.

On nibbles, GCC 13.3.0 compiled [tailcert.cpp](research/prescribed-cdc-register/tailcert.cpp) with `-std=c++20 -O3 -march=native -pthread -Wall -Wextra -pedantic -Werror` without diagnostics. The committed certificate came from an eight-thread run, which took 1,824 s and 664 MB. A second run with six threads reproduced `tail.txt` byte for byte in 1,093 s with 611 MB. Both runs reported `missing 0 capfail 0`, so every non-full product has a witness with sufficient bounds. With Python 3.12.3, [tailmods.py](research/prescribed-cdc-register/tailmods.py) regenerated the 44 files of `TailChecks` byte for byte. None of these runs is a premise of the Lean proof.

| Artifact | SHA-256 |
|---|---|
| Register | `f1ddc5e1962289440c470c4efe4b6e57a8bc660c6a0adfec79ddd6600d16fcce` |
| Contact formula | `3a2dc9150336d44bc32d519e77202bad1b6d2bd3841261fa17d491c75a5c2913` |
| Leaf witnesses | `86b06b9e36dfc099756602b93ec19087393365fa8085b4779e33d77b8dd4494c` |
| Thin-join certificate | `71661d20d63178a194e8259f46813788771bf58d30af72d50d104d193b34aba1` |
| Paper source | `b5c7e2df1e512d7b43dbe3e5ff0980c79e55d1dbb8b023c872be090ca6422972` |
| Paper PDF, 8 pages | `be15a27ed0946c88505f1583712ab553904de589217603829ae70982bc5a5273` |

Two builds in separate empty directories used Tectonic 0.17.0, cached resources, untrusted mode and `SOURCE_DATE_EPOCH=1797379200`. Their PDF files were byte-identical and printed no warnings. `qpdf` is not installed on nibbles. Instead `pdfinfo` read eight letter pages, `pdffonts` listed 15 fonts, all embedded, and a script checked the cross-reference stream and the offsets of all 31 direct objects. Pages 2, 3, 5 and 6 render pixel-identical to the previous edition. Pages 1, 4, 7 and the new page 8 were inspected.
