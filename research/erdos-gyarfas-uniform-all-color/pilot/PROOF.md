# Exact pilot of the uniform bound: bare cutoff eight or five

Every finite connected simple cubic graph polyhedrally
cellularly embedded in the projective plane whose second
quotient has at most eight bare vertices has a simple
cycle of length 4, 8, 16, or 32. On either closed connected
surface of Euler characteristic zero (torus or Klein
bottle), the same conclusion holds at most five bare
vertices. There is no bound on original order or face
length. Bare vertices are the unmarked vertices outside
facial triangles of the first quotient, as in
[the two-contraction proof](../uniform/CONTRACTION.md).

Suppose all four lengths are absent. The [preceding
Hall-cut theorem](../uniform/HALL.md) covers projective b≤6 and
χ=0,b≤4. By the [uniform independent-family bound](../uniform/PROOF.md),
\[
 |V(G_2)|\le(309197/78681)b-(311090/26227)\chi .
\]
The second core is simple cubic, so its order N is even.
Its simple dual has \(F=N/2+\chi\) vertices and \(3N/2\)
edges. As in the earlier bounds this forces F≥6 when
χ=1 and F≥7 when χ=0. Thus the new cases have the following
order windows (harmlessly including 16 when b=7 and 20 when b=8):
\[
\begin{array}{c|c}
(\chi,b)&N\\ \hline
(1,7)&10,12,14,16\\
(1,8)&10,12,14,16,18,20\\
(0,5)&14,16,18.
\end{array}
\]

For each fixed order, use the integer-relaxation model of
[FUSED.md](../uniform/FUSED.md), keeping the weighted compatibility
cuts of [HALL.md](../uniform/HALL.md). Also incorporate the new
[incompatible-family cuts](../uniform/PROOF.md) in the finite
model: each family has \(\sum d x\le N\) and its contacts
are bounded by compatible outside capacities
\(\lfloor d/2\rfloor\). Such contacts may use all endpoint
colors, including bare U; only the separate clean-family
cuts use \(\lfloor(d-u)/2\rfloor\). No tail is necessary in
the finite model because the simple dual gives d≤F−1.
Every face-state count and bare-star multiplicity is
a nonnegative integer. The first quotient's facial
triangle count T equals the number of second marks S, one
per contracted triangle.

For projective b=8 only, add a previous-result cut.
The [nine-unmarked projective theorem](https://github.com/derekblair/math-proofs/blob/f453b4c16a165b11315dac8cda86b4c8ce25bb0c/research/erdos-gyarfas-projective-nine-unmarked-complete/README.md)
gives an original 4-, 8- or 16-cycle whenever no more
than nine vertices are outside the original facial
triangles. That number here is \(u=b+T\). Hence under the
absence of the four target cycles at b=8 we must have
\(T\ge2\), encoded as at least six S incidences in the
face counts. This cut is not used for either other row.

Every resulting integer system is infeasible by the
supplied exact Farkas/branch certificates. At each leaf
the verifier checks integer multipliers whose column
coefficients are nonnegative but whose combined right
side is strictly negative. Each binary branch splits an
integer variable at \(z_i\le t\) vs \(z_i\ge t+1\).
The thirteen systems use thirty-one exact leaves, with
no census or numerical optimization in the replay.

Run \`python3 verify.py\`. The topology is written rather
than Lean-formalized. This is not an unrestricted result.
