# Verification of PR #172

**PARTIAL.** The fresh build and axiom audit have discharged `Census 14 509 19491385914000`. The draft supplies candidates for the other three inputs and states `CubicGraceful.through20` without census hypotheses. The complete checks at orders 16, 18 and 20 and the final import probe are pending. The build uses master through `41d9053bd0b1a5dca540707d52b6e35f491cf440`.

## Current formalization

The Lean sources at `9c6caa7ec885c029be6b4ee3e03db747ac266d08` use Lean 4.35.0 and the pinned dependencies. The fresh build uses `--trust=0 -DwarningAsError=true` and a new output directory. The order-14 check compiled all 509 connected and 31 disconnected entries and established the exact labeled count. The separate probe reported

```text
CubicGraceful.census14 : CubicGraceful.Census 14 509 19491385914000
'CubicGraceful.census14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

I regenerated all 151 certificate files from the compressed code stream. All files matched byte for byte. A case-insensitive scan of the 170 modules in the new family and the nine original dossier files found zero matches for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` or `opaque`.

The [seven-page paper](preprints/cubic-graceful/paper.pdf) describes the finite proof and the [proof map](lean/docs/cubic-graceful.md) links the modules. I ran three offline passes twice, inspected the rendered pages and confirmed that the independent PDFs were identical. The final passes had no warnings or box issues. The TeX SHA-256 is `d344df5e615e9141faebc1febd0622dbc705e400f46999df490fb5fb0cce742a`. The PDF SHA-256 is `2682e0864a75baad3e50b63e9331bbdc2be2d876ea9a994453f6ee05a85eccb2`.

## Candidate census checks

The degree bound, individualization argument, decoder isomorphisms and representative sample batches have passed editor checks, including the exceptional pair at order 20. The table reports the proposed certificate data.

| Order | Connected rows | Disconnected rows | Connected weight | Disconnected weight |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 509 | 31 | 19,491,385,914,000 | 15,245,900,670 |
| 16 | 4,060 | 147 | 50,233,275,604,512,000 | 29,683,109,280,825 |
| 18 | 41,301 | 809 | 187,663,723,374,359,232,000 | 84,114,515,340,655,800 |
| 20 | 510,489 | 5,855 | 975,937,986,889,287,117,696,000 | 335,974,271,076,054,435,825 |

## Earlier verification at `a88e60d3d`

The following is a historical record from before formalization of the four censuses. Its references to the earlier five-page PDF and earlier source hashes correspond to that revision.

**PARTIAL for end-to-end Lean verification.** The full through-20 claim passed the independent computational check. Lean proves the statement unconditionally through order 12. The four inputs at orders 14, 16, 18 and 20 remain external computations. The [five-page paper](preprints/cubic-graceful/paper.pdf) and [proof map](lean/docs/cubic-graceful.md) make this distinction explicit.

## What was checked

The headline at `f4e48a43da31a04a3b73cdcf28fb8bc0c8cf05e7` concerns finite connected simple cubic graphs with at most 20 vertices. I incorporated master through `379cd50b7e949009bb884ae26d104fb4b3dbe52b` before verifying the draft, then included `0ed875e0c1b436de2e45bfc1cbfd3cdf2660da78` after PR #169 landed. The final union includes master through `324d25f28ac9f7a1459ec0a558a6fd69b65c8106`. The intervening changes left the Lean pins, both sets of scoped modules and the census files unchanged.

A graceful labeling is an injection into the integers from 0 through the number of edges, realizing every positive difference up to that number exactly once on the unordered edges. The [formal definitions](lean/MathProofs/CubicGraceful/Graph.lean) use the actual Mathlib edge set, including its cardinality and unordered pairs. Cubicity means three neighbors per vertex. Connectivity is explicit. The degree sum and nonemptiness exclude odd orders and orders below four.

The [order-18](research/cubic-graceful-census/order18/README.md) and [order-20](research/cubic-graceful-census/order20/ORDER20.md) source dossiers supply 64 Lean rows each and external replay claims for the full catalogues. They do not supply a kernel proof of complete coverage. The additional prescribed-bridge, diamond and minimal-defect investigations are separate from the headline. I compiled their Lean modules, without relying on their auxiliary search counts or claiming a proof of those stronger graph statements.

## Original controls

All four source manifests passed `sha256sum -c SHA256SUMS`. I treated the dossier scripts as data. I independently parsed the packed order-18 rows and direct order-20 rows from the Lean source and checked endpoint bounds, distinct simple edges, connectivity, degree three, vertex injection, label bounds and the full difference multisets. All 128 passed. Each order had 64 distinct graph6 encodings. All 26 entries of `remaining20.g6` occurred among the order-20 controls.

The nine submitted Lean files compiled from scratch, each with `lean -j3 --trust=0 -DwarningAsError=true -R <source-directory> -o <fresh-object> <source>`. Every exit code was 0. A separate `LEAN_NUM_THREADS=1 taskset -c 15 leanchecker --verbose` replay of GracefulCheck, Rows0000, GracefulDirect, GracefulMask, GracefulRawSound, Rows20Control, Diamond, DiamondExterior and Tail exited 0. All their axiom reports were subsets of the three standard axioms.

## Independent census

I downloaded the [House of Graphs connected cubic lists](https://houseofgraphs.org/Cubic) at the nine even orders 4 through 20. I wrote a new producer and a standalone verifier. The latter reads only the supplied [integer codes](preprints/cubic-graceful/census/codes.txt.xz). It reconstructs the graph from one bounded endpoint per positive difference. It checks order, cubic degree, connectivity, canonical forms and automorphism multiplicities. It compares the sum of orbit sizes with an independent recurrence for connected labeled graphs at every order 1 through 20. No external numerical count is required. The results also agree with [Brinkmann, Goedgebeur and McKay, Table 1](https://dmtcs.episciences.org/articles/551/download#page=4).

Both C++20 builds used `g++ -std=c++20 -O3 -Wall -Wextra -Werror` and exited 0. The [verification instructions and per-order totals](preprints/cubic-graceful/census/README.md) include the complete data hashes. The verifier accepted all 556,471 classes with exact totals at every order (exit 0). Negative controls for an incomplete stream, a duplicate class, invalid endpoint count, unused digits and a malformed hexadecimal digit were all rejected (exit 1 each). A fresh producer run on six consecutive chunks reproduced the uncompressed stream exactly (cmp exit 0).

The SHA-256 of that stream is `36c95e0d2c09e52fc58b9227104d1714ad4bc08ee592345ec4477dbd2672352a`. These witnesses use a new encoding and a different input ordering. This independent confirmation does not attest the original source-only replay's uncommitted file hashes.

## Formal result and exact gap

The [new family](lean/MathProofs/CubicGraceful.lean) proves completeness of the small-order generator. The proof chooses a lexicographically maximal adjacency matrix, derives restrictions on the next row by exchanging vertices, and uses connectivity to rule out closed proper prefixes. It checks 1, 3, 24, 250 and 2,999 completed adjacency tables for orders 4, 6, 8, 10 and 12, respectively. These are surviving orderings, possibly repeated up to isomorphism. At order 12 the batch partition is itself checked against all 102 generated five-row prefixes. The Lean theorem `CubicGraceful.through12` quantifies over arbitrary finite vertex types.

The separate decoder proof covers all integer codes. The counting proof derives the orbit size by a bijection between permutations and pairs of a labeled copy and an automorphism. Theorem `covers_of_mass` turns pairwise nonisomorphism and equality with the labeled total into coverage. All of these results are unconditional.

The [through-20 theorem](lean/MathProofs/CubicGraceful/Main.lean) still needs precisely these four propositions.

```lean
CubicGraceful.Census 14 509    19491385914000
CubicGraceful.Census 16 4060   50233275604512000
CubicGraceful.Census 18 41301  187663723374359232000
CubicGraceful.Census 20 510489 975937986889287117696000
```

For each order the outstanding formal obligation is to supply the indicated number of pairwise nonisomorphic connected cubic representatives on the fixed vertex set, prove they are isomorphic to decoded graphs, prove their orbit sum, and prove the total cardinality of the labeled class equals that same integer. The standalone verifier checks these facts outside Lean. Neither the original 128 examples nor the generic Lean theorems alone discharge those propositions.

## Fresh build and audit

The new Lean sources checked at `888053771f9629e8ccdf2583da2499d93ce75692` are byte-identical at completion. I used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and checked all nine dependency revisions against the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both sets of Lean builds used the shared lock, disk checks and empty output directories on the workshop volume. The new build's search path contained only its own fresh output and the pinned dependencies in addition to the toolchain.

| Check | Outcome |
| --- | --- |
| `lean -j1 --trust=0 -DwarningAsError=true -R lean -o "$object" "$file"` for each module in dependency order | All 12 exited 0 with empty diagnostics, including the order-12 batches |
| Import probe with `--trust=0 -DwarningAsError=true`, printing the key predicates, the signatures of `through10` and `through20_of_censuses`, and 17 axiom lists including `through12` | Exit 0 |
| `LEAN_NUM_THREADS=1 taskset -c 15 leanchecker --verbose MathProofs.CubicGraceful` | Exit 0, replayed precisely the 12 modules reachable from the umbrella |
| Case-insensitive sweep of all 21 scoped Lean files for `sorry`, `admit`, `native_decide`, or declarations marked `axiom`, `unsafe`, `opaque` | No matches, grep exit 1 |
| Recheck of the new family's per-file hashes after replay and after the master union | All 12 matched |

The SHA-256 of the checksum list produced by `sha256sum lean/MathProofs/CubicGraceful/*.lean lean/MathProofs/CubicGraceful.lean` in C locale is `614545eeba6506667cf15de4dc4fb7d50d4baf7409985912a56f04e38b92daec`. The import probe reported

```text
'CubicGraceful.decode_labeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.decode_graceful' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.copies_mul_aut' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.covers_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.enumerate_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.accepts_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.of_batch' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.order4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.order6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.order8' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.order10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.order12' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.through12' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.through10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.Census.atOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.through20_of_censuses' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Paper

I ran three offline passes of `pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex` in each of two separate directories with the existing `alexgshaw/overfull-hbox:20251031` image and `SOURCE_DATE_EPOCH=1797206400`. Each build exited 0. The final passes reported no warnings or box issues. The PDFs compared byte for byte with each other and with the committed file. I inspected all five rendered pages.

| Artifact | SHA-256 |
| --- | --- |
| [paper.tex](preprints/cubic-graceful/paper.tex) | `d3fbce27088257479f6c3c81e8725228d502ad93766326b8eedceca7a614fbfa` |
| [paper.pdf](preprints/cubic-graceful/paper.pdf) | `fdb9faa72d989c3398f6ae957dee1ad79a22fa6cbe427a5283d1da6595bcb66d` |
