# Excluding four subplanes in a pencil in a Tomar arc of order twelve

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/TomarPencil/) · [Verification report](../../VERIFY-165.md)

**Proved in Lean.** [`TomarPencil.no_pencil`](../../lean/MathProofs/TomarPencil/GridCoverage.lean) gives `IsEmpty (Pencil A)` for every arc satisfying the secant incidences on page 1. Theorem 1 forces a full block. The spread argument then excludes both possible frequency patterns. This proves the corollary independently of [Tomar’s Theorem A](https://hexagonmath.org/pdf/2611.00389v1). The [theorem map](../../lean/docs/tomar-pencil.md) and [pages 34–35](paper.pdf#page=34) explain the formal proof.

The [ambient theorem](../../lean/MathProofs/TomarPencil/PencilExclusion.lean) `no_projective_pencil` starts directly with a finite projective plane of order twelve and the zero-or-four line condition. Lean derives the arc size and the centre’s membership. [Page 36](paper.pdf#page=36) also bounds the number of closed subplanes in the arc by eight, or six assuming that each line belongs to at most two. See [PlaneBound](../../lean/MathProofs/TomarPencil/PlaneBound.lean).

* The kernel checks that 188 deficit patterns suffice and that reordering the packet columns reduces them to 34 types. Excluding repeated unbalanced labels across distinct triples leaves 19. Charge bounds eliminate eleven types and forced links eliminate four more. For each of the four remaining types Lean covers each packet by lists of 102, 432 or 414 layouts. The chart assignment transports all four directions at once. `label_census` supplies the simultaneous labeling and single-row matches for every sieved board. The projection and compatibility proofs then give `Pencil.concentrated`, Theorem 1.
* Three closed planes on one line force a fourth and a transversal design with 81 rows and five columns. Lean constructs an extension by 117 spreads. For a pencil the array must also have three simultaneous TD(4,3) subarrays sharing a triple in one column and disjoint in the other three affine columns. For each of the 108 spreads off the axis, six transversal rows determine all ten blocks. Lean reduces nonextension to rejection of an exact-cover search on the remaining block pairs. In the three columns away from the shared triple the array splits into nine Latin squares of side three. A residue test rejects misaligned marked triples if two are lines, and the actual pencil forces all twelve triples onto a common direction. The matching and cyclic count tests restrict the candidates. Exactly nine spreads through the common marked block must cover every internal target of the six off-diagonal squares. The theorem `packingCases` rejects the remaining 99-spread search. Lean proves this via `cliqueCases` on two possible frequency patterns, with divisibility tests on both the full and residual target sets. A clique here chooses compatible nine-spread families at all twelve blocks of a given direction. Lean rules out the mixed pattern and proves the seven-anchor test on page 28. In the uniform pattern, support at the twelve vertical anchors forces all signs positive. A moment calculation gives three normal forms. Exact covers exclude every compatible distinguished column for each one.

The independent computation below uses the orbit enumeration on page 5. The deficit classification gives a separate way to organize a formal census.

## Reproduce the independent computation

From the repository root, with Python 3.10 or newer and the standard library, run

```sh
python3 -B preprints/tomar-pencil/verification/verify.py
```

The program reads the checked-in Lean catalog for a final byte comparison. It uses no archived search data, external solvers, network, or cached objects. It writes progress to standard output. The independent implementation consists of the following files.

* [packets.py](verification/packets.py) enumerates masks, grids, transports, stabilizers and compatible lifts. Packet masks use the 27 lexicographically ordered zero pairs. Grid indices use the row-major product, with the third grid varying fastest.
* [spreads.py](verification/spreads.py) tests the endpoint sums, even dot products and proper edge colorings. It generates rows and exhausts exact covers on the four singleton directions, retaining their common line-pair masks.
* [emit.py](verification/emit.py) orders each set of masks numerically, sorts the lists stably by length, and renders the Lean declarations. Ties use the star order 0, 1, 2, 3.
* [verify.py](verification/verify.py) joins the stages and checks a positive control outside the theorem's domain. On the fully concentrated chart it checks that each of four explicit masks comes from an exact cover and that the masks are disjoint. This control makes no assertion of ambient realizability.

The expected counts are 226,694 partitions, 3,177,800 charts, 236,444 charts after the degree tests, and 322 after coloring. Among those 322, the smallest incompatible subsets have sizes 1, 2 and 3 in 32, 285 and 5 cases, respectively.

## Independent check from the four types

Two additional standard-library programs read the Lean source as data. Run them from the repository root with assertions enabled.

```sh
python3 -B preprints/tomar-pencil/verification/labels.py lean/MathProofs/TomarPencil
python3 -B preprints/tomar-pencil/verification/numbered.py lean/MathProofs/TomarPencil
```

[labels.py](verification/labels.py) decodes the four entries of `Tiles.remaining` in file order. For each one it assigns all 27 edges according to the remaining degree capacities and endpoint inequalities. Within a packet it enumerates grids with the least edge in the corner and its row and column sorted. It splits the disjointness graph into the two required color families. Each family has maximum degree two and therefore admits two colors exactly when it is bipartite. The program compares the complete surviving set to a separate expansion of the catalog by label permutations, packet orders and even grid flips. It also checks that different catalog entries have disjoint expansions.

| Type index | Edge partitions | With grids passing coloring | Surviving labeled charts | Expanded charts | Catalog entries |
|---|---:|---:|---:|---:|---:|
| 0 | 400 | 8 | 64 | 64 | 2 |
| 1 | 2,482 | 4 | 32 | 32 | 2 |
| 2 | 11,200 | 24 | 352 | 352 | 22 |
| 3 | 44,495 | 944 | 27,648 | 27,648 | 296 |

[numbered.py](verification/numbered.py) reconstructs the six-object rows by assigning the three unused zeros to slots. It recomputes the four lists per entry, using the least-index pivot among those with the fewest live rows. It also regenerates the two packed integers and the width for each table and compares them to `ProjectionData1` through `ProjectionData6`. The expected totals are 1,288 tables, 189,284 candidate rows and 11,018 masks counted across lists.

The Python checks supply independent evidence about grid labeling. The Lean proofs only rely on the numerical certificates after checking them by kernel reduction.

## Worked example

From the repository root, run the [independent check](verification/packing.py) with Python 3.10 or newer.

```sh
python3 -B preprints/tomar-pencil/verification/packing.py
```

It constructs the five columns on page 18, checks the 40-point design and all 36 subarrays, and verifies the nine spreads. Their 405 distinct unordered pairs include all 81 targets through the common block. It then uses the coordinate enumeration on page 19 to generate the 972 candidates. The witness intersects 384 in zero rows, 576 in one and 12 in six. The general divisibility implication is proved in Lean. The enumeration concerns this particular design.

## All distinguished columns for the affine family

The [family checker](verification/affine_family.py) reuses the row, line and spread formulas from the worked example. It enumerates the 648 transversals and 63,666 partitions of the 81 rows into nine transversals, with each partition represented once. Its 7,776 possible spreads precede the choice of the fifth column. Run it from the repository root with assertions enabled.

```sh
python3 -B preprints/tomar-pencil/verification/affine_family.py
```

The first missing pair involves two affine blocks in 51,840 partitions, an affine block and a row in 11,664, and two rows in 144. The remaining 18 partitions each have a nine-row divisibility witness. This proves Proposition 2 by computation for the four fixed columns and directions on page 18. Page 33 recovers these counts as one of three cases.

## Mixed frequency pattern

[Proposition 4](paper.pdf#page=22) uses a standard-library enumeration that is independent of the formal reduction. Run the checker from the repository root with Python 3.10 or newer.

```sh
python3 -B preprints/tomar-pencil/verification/mixed.py
```

The program normalizes each of the nine shared triples by equality pattern. Eighteen grids pass the agreement rules on representatives. It generates their companions, applies the diagonal conditions, tests the six lines on each side against the twelve Latin functions and tries the remaining nine pairs of offsets. The counts across all offsets of the fifth-symbol labels are

| Coefficients in the reverse order | Diagonal tests | Line tests | One more spread |
|---|---:|---:|---:|
| 1, 1 | 360 | 0 | 0 |
| 1, −1 | 144 | 0 | 0 |
| −1, 1 | 0 | 0 | 0 |
| −1, −1 | 24 | 6 | 0 |

The [Lean enumeration](../../lean/MathProofs/TomarPencil/MixedTables.lean) also excludes all normalized diagrams. For the line test it uses only pairwise agreement in at most one coordinate. The separate geometric lemmas prove the class partitions, the three types of spreads, the coupling and the local incidences on pages 23–24. [ChartAssembly](../../lean/MathProofs/TomarPencil/ChartAssembly.lean) proves `mixedPlacement`. It constructs a single consistently numbered chart, completing the Lean proof of Proposition 4. Page 26 describes the construction.

Page 27 gives two matching tests for arbitrary aligned subarrays, proved in Lean. The proved statement `UniformCases` excludes the clique on every uniform design passing these tests and the previous restrictions. Page 28 proves an equivalent test. Keep the prescribed vertex and six others. Add every candidate using only residual pairs. Exactly 108 candidates without a repeated pair are necessary and sufficient. This determines the last five vertices. The [verification report](../../VERIFY-165.md) records the build, axiom audit and replay.

## Uniform frequency pattern

[Proposition 8](paper.pdf#page=29) gives an independent computer-assisted exclusion for **all** uniform inputs in the pencil reduction. The following checkers reproduce the counts on pages 30–33 independently of the Lean certificates. From the repository root, use a C++17 compiler and Python 3.10 or newer with assertions enabled. No input tables or solver are needed.

```sh
work=$(mktemp -d)
cd preprints/tomar-pencil/verification
g++ -O3 -std=c++17 -Wall -Wextra -pedantic -Werror uniform_local.cpp -o "$work/local"
"$work/local" > "$work/support.txt"
python3 -B uniform.py "$work/support.txt"
```

[uniform_local.cpp](verification/uniform_local.cpp) enumerates support for one anchor without using the distinguished column. A word consists of four common signs after the two reversals, then six signs for each of the two remaining columns. A set bit means positive. Each printed line gives a sign word and a base-three integer encoding the twelve offsets, most significant digit first. The offset order is by cell `(u,i)` in lexicographic order with `u=1,2`, then by side `1,2`. Each word's six shift vectors give the reduction basis. The program records all solutions for each reduced offset, including the full kernel. The result contains 22,977 pairs on 793 words. SHA-256 of the output with LF newlines is `ec0c44676febce11eb589ddebdb5a6479b7a2e3cfe7fb70473156fbc9b407d2f`.

[uniform.py](verification/uniform.py) joins the twelve lists. The first three yield 6,272 sign arrays and all twelve leave 181. Projection of the 18 offsets into the twelve lists and exact membership testing leave only positive signs. After changing intercepts the three offset strings are `000000000000000000`, `001221220110112002` and `002112110220221001`. Lean proves the formula for the offsets once positivity is known.

[uniform_finish.py](verification/uniform_finish.py) takes each of the three arrays, generates all transversals and partitions, and checks the three kinds of pair and the divisibility obstruction. Each of the two nonzero arrays has 1,620 preliminary candidates, 135 transversals and 375 partitions. Every such partition misses an affine pair. The zero array independently reproduces the counts on page 20, including the 18 partitions that need divisibility. The source uses line slopes directly. In the Lean coordinates, direction indices 0, 1, 2, 3 mean vertical, zero, minus one, plus one respectively.

## Kernel certificates

[`Uniform.signs`](../../lean/MathProofs/TomarPencil/UniformSigns.lean) uses a second coordinate system in which six chosen rows and three omitted lines are the nine sites of a ternary plane. [`Uniform.endings`](../../lean/MathProofs/TomarPencil/CoverEndings.lean) checks the partitions using verified lists of exact covers and two representative starts at parameter zero. Both statements retain their original definitions in [UniformNormal](../../lean/MathProofs/TomarPencil/UniformNormal.lean).

The generated Lean data are checked in. The [certificate generators](verification/certificates/) are optional and use Python and NumPy. From the repository root, regenerate in a temporary directory and compare to the tracked files with

```sh
python3 -B preprints/tomar-pencil/verification/certificates/generate.py --check
```

To check the proof with dependencies available at the repository pins, start in [lean](../../lean/) and run

```sh
lake build MathProofs.TomarPencil
lake env lean --trust=0 -DwarningAsError=true TomarPencilAudit.lean
lake env leanchecker --fresh -v MathProofs.TomarPencil
```

The [audit](../../lean/TomarPencilAudit.lean) checks the axiom dependencies of every declaration, including private ones. See [VERIFY-165.md](../../VERIFY-165.md) for the isolated trust-zero build and replay.

## Reproduce the PDF

The source uses LaTeX with Latin Modern. With Tectonic 0.17.0 and its cached bundle, in a scratch directory containing a copy of `paper.tex`, run

```sh
SOURCE_DATE_EPOCH=1797336000 tectonic --only-cached --untrusted --keep-logs paper.tex
```

The Lean project pins its toolchain and dependencies under [lean](../../lean/). The family entry point is [MathProofs.TomarPencil](../../lean/MathProofs/TomarPencil.lean).
