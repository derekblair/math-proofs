# Excluding four subplanes in a pencil in a Tomar arc of order twelve

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/TomarPencil/) · [Verification report](../../VERIFY-165.md)

The paper gives a computer-assisted exclusion of the zero-block-free case. An independent computation uses disjoint pairs of secants and exact covers on singleton radials. For a full block it uses [Tomar's Theorem A](https://hexagonmath.org/pdf/2611.00389v1) to exclude the resulting third subplane through a line. The overall Lean status is **partial**. Pages 6 through 13 explain the formal reductions. The [Lean map](../../lean/docs/tomar-pencil.md) gives the theorem names and statements.

* The kernel checks that 188 deficit patterns suffice and that reordering the packet columns reduces them to 34 types. Excluding repeated unbalanced labels across distinct triples leaves 19. Charge bounds eliminate eleven types and forced links eliminate four more. For each of the four remaining types Lean covers each packet by lists of 102, 432 or 414 layouts. The projection checker reduces mask inclusion to matching individual rows of the four directions, and the compatibility checker rejects the 322 supplied tables. `LabelCensus` still requires the simultaneous labeling and row matches for every sieved board.
* Three closed planes on one line force a fourth and a transversal design with 81 rows and five columns. Lean constructs an extension by 117 spreads. For a pencil the array must also have three simultaneous TD(4,3) subarrays sharing a triple in one column and disjoint in the other three affine columns. For each of the 108 spreads off the axis, six transversal rows determine all ten blocks. Lean reduces nonextension to rejection of an exact-cover search on the remaining block pairs. In the three columns away from the shared triple the array splits into nine Latin squares of side three. A residue test rejects misaligned marked triples if two are lines, and the actual pencil forces all twelve triples onto a common direction. The remaining classification and rejection are open in Lean.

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

## Reproduce the PDF

In a scratch directory containing only a copy of `paper.tex`, use plain pdfTeX.

```sh
SOURCE_DATE_EPOCH=1797249600 FORCE_SOURCE_DATE=1 \
  pdftex -ini -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
```

The Lean project pins its toolchain and dependencies under [lean](../../lean/). The family entry point is [MathProofs.TomarPencil](../../lean/MathProofs/TomarPencil.lean).
