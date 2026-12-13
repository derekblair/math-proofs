# A separate barrier for block Hamming-weight rules

This complements the [affine and quadratic barriers](PROOF.md)
for Erdős #86. Its edge predicates may have high algebraic degree
and Fourier norm. It is a restricted density result, not a bound
for all square-free cube graphs or a Lean formalization.

Partition the directions of \(Q_n\) into \(b\) nonempty blocks.
In a block Hamming-weight description \(H\), the presence of a
direction-\(i\) edge may be an arbitrary function of the vector
of Hamming weights of the blocks, with the bit \(i\) excluded
from its own block. Different directions can use completely
different functions. In fact the proof permits arbitrary
dependence on the entire outside assignment, not just its
block weights.

**Theorem.** Let \(G\subseteq Q_n\) be square-free and let
\(\delta=|E(H)\setminus E(G)|/(n2^{n-1})\). Then
\[
            \rho(H)\le \frac12+\frac b{2n}+\sqrt{\delta}.
\]
In particular no sequence with a vanishing fraction of
blocks and a vanishing edit distance to a block Hamming-weight
description can give a constant surplus above half. With a
single block the exact maximum edge count of a square-free
description is \((n+1)2^{n-2}\) for \(n\ge2\).

Fix a block of size \(s\ge2\) and an outside assignment.
In this \(s\)-cube write \(a_i(k)\) for the bit selecting edges
of direction \(i\) whose lower endpoint has internal weight
\(k\), for \(0\le k<s\). The count of these direction-\(i\)
edges is \(\sum_{k=0}^{s-1}\binom{s-1}k a_i(k)\).
By Pascal's identity this is exactly
\[
       \sum_{k=0}^{s-2}\binom{s-2}k
                    \bigl(a_i(k)+a_i(k+1)\bigr).
\]
Let \(p_k\) count directions selecting both \(k,k+1\).
For every pair of those directions, the corresponding
square on any size-\(k\) subset avoiding both directions
is full in \(H\). These are all distinct, so there are
\(\sum_k\binom{s-2}k\binom{p_k}2\) such full squares.
Each clipped edge in the slice destroys at most \(s-1\)
full squares. If \(R\) edges were clipped in this slice,
then
\[
      \sum_k\binom{s-2}k(p_k-1)_+^2 \le 2R(s-1).
\]
Also \(\sum_i (a_i(k)+a_i(k+1))\le s+p_k\).
Putting \(W=2^{s-2}\) and using Cauchy--Schwarz, the edge
count of \(H\) in this slice is therefore at most
\[
         (s+1)W+\sqrt{2WR(s-1)} .
\]

Sum over all \(2^{n-s}\) slices of this block; the total
weight \(W\) becomes \(2^{n-2}\). Cauchy--Schwarz gives
the same bound with that weight and the full \(R\) for
this block. For a singleton block the base term \(2W\)
already bounds every edge of that direction. Finally
sum over blocks, use \(\sum(s-1)\le n\), and divide by
\(n2^{n-1}\). This proves the estimate even when \(H\)
has full squares and \(G\) adds edges outside \(H\).
The approximate statement follows by also bounding
\(|E(G)\setminus E(H)|\).

For one block and no clipping, the upper bound is attained:
take one direction entirely present and use the same
alternating lower-weight rule for all other directions.
At most one direction selects two consecutive weights,
so a full square never occurs. The count is exactly
the claimed value.
