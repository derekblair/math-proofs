# An even 27-point spectrum cannot have exactly five weight-18 directions

Let S be 27 distinct points of the eight-dimensional binary space. Suppose every nonzero linear form evaluates to weight in {10,12,14,16,18} on S. Then exactly five forms of weight 18 is impossible. In the thirteen-correction half-distance-160 endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), this excludes exactly five nine-site cuts at **every correction rank**, and lowers the previously established correction-rank-seven bound to four. The full conjecture remains open. This is an exact computer-assisted proof, not yet verified in Lean.

## The span of five

Five such forms cannot lie in a three-dimensional space. The seven nonzero forms there would have total weight at least 5·18+2·10=110, while every point of S contributes at most four, giving a total of at most 108.

In dimension four a set of five distinct nonzero forms has exactly one dependency. Its support has size 3, 4, or 5. In each case the dependent form is a sum over that subset, so after choosing and ordering a basis there is just one type. The normalized representatives {1,2,3,4,8}, {1,2,4,7,8} and {1,2,4,8,15} all occur among the eleven supports exhausted in the [rank-four replay](RANK-SEVEN-D160-W13-FIVE-NORMALS-MUST-BE-INDEPENDENT.md). That spectral replay uses only these fixed weight-18 supports and the given palette, not any additional correction-set condition. It therefore excludes the whole four-dimensional case regardless of correction rank.

## Five independent forms

Choose a span U of the first four independent forms, labeled 1, 2, 4, 8. Their weights are 18, and the remaining nonzero forms in U have weights in {10,12,14,16}. As before, the spectrum projects to a vector of sixteen fiber sizes n_x on the dual of U. Of 794,585 allowable total-weight assignments, 16,232 integral fiber assignments remain, with 883 orbits under the quotient linear group.

The fifth high form belongs to one nonzero coset of U in the full dual. Write each spectral point as (x,t), where the residual coordinate t has dimension four. Choose a basis of residual characters in which that exceptional coset has index 1. For each residual character e, form the tuple of signed sums of e on the sixteen fibers. Its 16-point quotient Fourier transform is in the usual palette {-5,-1,3,7}, with one change: for e=1 it contains exactly one -9. All other e are regular.

Enumerate the exact regular and exceptional rows and their squares separately. The total Parseval energy across the 14 regular rows and the one exceptional row gives a necessary bound on each row's possible energy. Assign the square rows across the residual character space. At each step the full assigned Fourier-square prefix of each fiber must come from one of its literal subsets of 16 points of the required size. Use the previous per-column Parseval and subspace tests as well. Choosing the basis greedily by minimal row outside the current span is valid for basis indices 2, 4 and 8, with the exceptional basis vector 1 held fixed; the exceptional square row is not compared to the regular ones.

For each complete square assignment, reconstruct the allowed signed rows, including exactly one -9 in the exceptional coset. Recursively assign whole point subsets in each fiber, rejecting as soon as any signed table has no compatible completion. A linear shear t → t + Lx can put zero in each chosen independent nonempty fiber without changing which residual coset is exceptional. It need not fix the position of the -9 inside that coset, and the solver does not require that position. The allowed signs are checked simultaneously for the same subsets in every residual character. All 883 projection orbits give no lift. The six exact shards inspect 3,271,509,486 prefix nodes and 41,666 complete square assignments.

The argument allows a zero point in S; it does not require the zero-column case to be independently excluded. Nothing here claims priority over published code classifications.

## Replay

Decode [the adjacent base64 gzip bundle](w13-five-normals-excluded-1422.tar.gz.b64), unpack and run `bash replay.sh` with C++20 and Python 3. The replay reproduces the two independent quotient inversions, all 883 signed-lift decisions in six disjoint shards, and 18 exhaustive row-palette controls. The linked rank-four bundle handles the three dependent shapes. Neither replay uses a numerical optimizer or an external code database.
