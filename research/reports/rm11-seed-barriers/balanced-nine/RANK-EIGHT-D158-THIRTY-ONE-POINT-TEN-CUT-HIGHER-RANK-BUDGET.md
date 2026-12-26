# Higher-rank ten-cuts: spectral pressure without residue signs

This is the rank-six and rank-seven continuation of the [rank-five projection](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-PROJECTIONS.md) for a 31-point minimum-ten cut in the weight-136, half-distance-158 branch. It does not exclude either rank.

## Rank six

The seven-dimensional common tangent has one nonzero direction annihilating the short affine six-space. At this direction the unsigned short coefficient is ten. The other side's coefficient has absolute value at most one and is odd; its two cell sizes are therefore ten and eleven. For every nonzero direction in the common six-dimensional short coordinates, the unsigned bound on all lifts gives
[
  |A_y|+|B_y|+|C_y|\le 11
]
for the short, ten-site opposite, and eleven-site opposite cell transforms. This uses both choices of transverse character and both choices of hyperplane lift, so the independent signs on the two opposite contributions are available.

Both opposite cells have affine rank at least five. If either had rank at most four, there would be a two-dimensional annihilator of its affine tangent. For a nonzero character in it the relevant opposite coefficient would have magnitude at least ten, forcing the *even* short ten-site transform to vanish. Project to the four cells of the annihilator; inversion makes the short counts all equal to ten divided by four, impossible. If the eleven-site cell has rank five, its annihilator normal splits the short and the other opposite ten-site cells 5/5. If the ten-site opposite cell has rank five, its normal splits the short 5/5 and the eleven-site opposite 5/6. The two normals are distinct when both cells have rank five.

For each of the 64 directions $y$ let $k_y$ be the number of nonzero signed residues of the three cell transforms over the field of order three. The four signed ambient values over $y$ are the short residue plus each of the four signed sums of the opposite two residues. The zero counts for $k_y=0,1,2,3$ are respectively $4,0,2,1$, regardless of the signs. In particular
[
  \sum_y k_y\le 64+2Z\le88,
]
where $Z$ is the ambient zero count budgeted at twelve. More exactly, if $n_k$ counts positions of multiplicity $k$ and $T=\sum k_y$, then $64+2Z-T=9n_0+3n_2$.

The [basis-normalized exact census](short-rank-census.cpp) evaluates signed spatial cells over six coordinates, or over five and doubles the spectral weight to lift it to six. On the all-rank-six branch the smallest possible three support sizes are $(28,28,29)$, and the next admissible increase for any one support is three. Therefore only four weight triples survive. For $(28,28,29)$ the multiplicity histogram is $(n_0,n_1,n_2,n_3)=(0,53,1,10)$. For $(31,28,29),(28,31,29),(28,28,32)$ it is $(0,52,0,12)$. Every one of these profiles spends exactly twelve zeros. In particular the nonzero-support parity is odd everywhere except the one multiplicity-two position in the first profile. The [finite checks](rank67-budget-check.py) verify the residue table and profile arithmetic.

## Rank seven

There is only one opposite cell, of size 21, and its tangent rank must be seven: a nonconstant normal on which all of it agrees would have unsigned coefficient 21, exceeding the cutoff by itself. If $P,Q$ are the nonzero signed Walsh supports of the short and long cell, the 128 pairs of ambient lifts give
[
    2|\overline{P\cup Q}|+|P\cap Q|\le12.
]
So $Q$ differs from the complement of $P$ at at most twelve positions, with double cost at missing positions. The ten-site rank-seven short census leaves sizes 62, 68, 71, 74, 77, 80, 83, 86, 89, 92, 95, 98, 104, 107, recorded in [the exact output](short-rank-census.log). For instance, a short support of size 107 leaves at most 33 nonzero long frequencies. The long cell should now be searched with this signed-complement constraint and its full rank and unsigned cap, not with a three-cell mechanism.

All census counts are normalized basis rows, not affine orbit counts. The rank and cutoff arguments are written, and the numerical pieces exact external replay; none is advertised as an end-to-end Lean proof or a solution of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
