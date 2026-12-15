# Excluding four subplanes in a pencil in a Tomar arc of order twelve

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/TomarPencil/) · [Verification report](../../VERIFY-165.md)

The paper gives a computer-assisted exclusion of the zero-block-free case. An independent computation uses disjoint pairs of secants and exact covers on singleton radials. For a full block it uses [Tomar's Theorem A](https://hexagonmath.org/pdf/2611.00389v1) to exclude the resulting third subplane through a line. The overall Lean status is **partial**. Pages 6 through 9 explain the formal reductions. The [Lean map](../../lean/docs/tomar-pencil.md) gives the theorem names and statements.

* The kernel checks that 188 deficit patterns suffice and that reordering the packet columns reduces them to 34 types. Excluding repeated unbalanced labels across distinct triples leaves 19. A charge bound on aligned triples of cells eliminates eleven of these, leaving eight possible types before the full grid census. Lean proves the projected row search exhaustive and rejects the 322 supplied tables. The remaining `EightCensus` obligation is to cover all placements of those types that pass the tests and prove inclusion of their computed masks in the lists.
* Three closed planes on one line force a fourth and a transversal design with 81 rows and five columns. Lean constructs an extension by 117 spreads. For a pencil the array must also have three simultaneous TD(4,3) subarrays sharing a triple in one column and disjoint in the other three affine columns. For each of the 108 spreads off the axis, six transversal rows determine all ten blocks. Lean reduces nonextension to rejection of an exact-cover search on the remaining block pairs. The classification and rejection of the relevant inputs remain external.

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

## Reproduce the PDF

In a scratch directory containing only a copy of `paper.tex`, use plain pdfTeX.

```sh
SOURCE_DATE_EPOCH=1797249600 FORCE_SOURCE_DATE=1 \
  pdftex -ini -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
```

The Lean project pins its toolchain and dependencies under [lean](../../lean/). The family entry point is [MathProofs.TomarPencil](../../lean/MathProofs/TomarPencil.lean).
