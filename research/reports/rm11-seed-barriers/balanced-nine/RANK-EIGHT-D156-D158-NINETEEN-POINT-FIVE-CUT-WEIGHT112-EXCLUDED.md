# A five-site cut cannot have centered weight 112

In the nineteen-point rank-eight profiles of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), centered weight 112 on a five-site side is impossible at both remaining half-distances. The other five-site templates remain. This is a written sign obstruction with an exact arithmetic replay, not a Lean proof.

Such a side has affine rank three. Normalize an affine basis and the signs on it; the remaining column and its sign give the finite chart. The lifted integer Walsh row on the three-dimensional hull then has one value −80, four values +16, and three values +48, as checked by the replay. Like the [three-site case](RANK-EIGHT-D156-D158-NINETEEN-POINT-THREE-CUT-EXCLUDED.md), codimension four forces the ordinary quadratic phase, even correction count and zero correction XOR. The signed palette, with at most 27 correction terms, forces T=−26 at A=−80, T∈{2,6} at A=16, and T∈{10,14,18,22} at A=48.

Negate T and translate the peak to zero, preserving a signed correction set. The value at zero is now +26, so every one of its 26 correction terms is positive. Summing its transform on the three-dimensional hull counts eight times the number of points in the dual flat. That sum is nonnegative, but the forced signs give the upper bound 26−4·2−3·10=−12. This rules out the template.

Replay: `python3 w136-m19-three-cut-signs-1955.py`.
