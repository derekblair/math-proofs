# At least eleven singleton cells at restricted polar rank two

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum-direction span U with restricted
polar rank two requires at least eleven singleton cells.
The [previous exclusion](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-SEVEN.md)
reached nine. This is a written reduction with exact external
replays, not an end-to-end Lean proof or a solution of the conjecture.

At nine singletons the exact scalar/cubic intake forces the
restricted quadratic digit q to have weight 32. It leaves
singleton span dimension four or five. As in the seven-singleton
reduction, choose q=y1*y2 in the dual coordinates of the singleton
span. The third cut bit K is cubic, with homogeneous cubic part
determined by the singleton sites A alone. If u and v are the
numbers of W=5 and W=1 directions inside U, its two counts are
`|K|=95−v+u` and `|K & q|=u`. The projected moments require u even.
The normalized intake gives 54 geometry/spectral charts, sharing
38 distinct cubic-part and v specifications.

For each specification enumerate all 2^28 quadratic-and-linear
tails with zero constant. Only 38 words pass the two counts;
14 survive the first quotient occupancy check. The independent
three-block implementation obtains the same words: condition on
the two coordinates of q. On the three blocks with q=0, K has
total weight 95−v. Once the quadratic-and-linear part on the
first block is fixed, the other two blocks vary independently
by affine forms on five variables. The fourth block is then
determined up to one constant bit. This is a second exact way
to enumerate every tail.

On the annihilator of A, let D denote the 12 doubleton sites.
The singleton Walsh value is 9, so the D spectrum at nonzero
annihilator characters is -4 when K=0 and either -8 or 0 when K=1.
Invert these options to enumerate all quotient counts. For each
compatible chart, choose the exact sites of the zero quotient
cell outside A and with the prescribed origin flag. At each
frequency in the dual of A, enumerate the corresponding
quotient spectra allowed by q and K. Inverting them must give,
in every cell, an integer with the parity and magnitude of its
mass, and at the zero cell must give its actual known Walsh value.
Every one of the 22 eligible fixed-cell checks fails at some
frequency. Thus the 14 words do not correspond to any admissible
unsigned support.

The [source archive](w136-m33-min12-rank7-restricted-r2-nine-1018.tar.gz.b64)
and [fresh terminal](w136-m33-min12-rank7-restricted-r2-nine-1018-terminal.log)
cover the exact normalized inputs and exclusions. Decode and extract,
then run `bash replay.sh` using Python 3 and C++20. To regenerate
the intake pass a local copy of the
[published cubic representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
