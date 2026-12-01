# Matching-edit four-cycle counts capture arbitrary fixed-matrix row queries

Given a fixed q-by-r matrix M and a vector x of length r, consider
a chronological stream of coordinate additions to x and requests for
one coordinate of Mx, with queries evaluated at their exact position.
This reduces to exact signed four-cycle deltas with a matching of
editable edges. The transformation uses 2(q+r) graph vertices,
O(qr+q+r) construction work, one edge edit per coordinate addition,
and two edge edits per row query. It is valid both on and offline.

Use two separate vertices u_i,v_i for each of the q row types and
each of the r column types. Make each type's private pair editable.
The fixed graph has two disjoint layers. In the first it has
u(row i)u(column j) of weight M_ij. In the second it has
v(row i)v(column j) of weight 1. All other fixed weights are zero.
An editable column edge carries x_j. All editable row edges start at
zero and are restored to zero after every query.

To ask for row i, add 1 to its editable edge, read the resulting
delta, and subtract 1 using a second edit. A length-three simple
path between that edge's endpoints cannot use any editable edge in
its first or last step, because the editable pairs form a matching
and using the query edge would repeat an endpoint. It must use an
editable middle edge, as these are the only interlayer edges, and
the fixed first and last steps force that middle edge to be a
column j. The relevant path has weight M_ij x_j. Summing its
contribution over j gives exactly (Mx)_i. The second edit has
opposite delta and completely restores the query edge. Signed
weights and zero entries cause no exception.

Conversely, for matching editable support the [pair-kernel
derivation](../offline-signed-c4-sparse-edits/RESULT.md) has no
three-or-more-editable-edge residual, since the first and last
edge of any relevant simple path are immutable. The query is a
constant plus one coordinate of Kx before the point edit, with
K and the constant precomputable by two square products and a
quadratic kernel construction. Thus the matching-edit restriction
already supports arbitrary fixed-matrix row queries, and the linear
part is not structurally low rank in general: in the reduction the
kernel on row and column types has block form [0 M; M^T 0], of
rank 2 rank(M).

No lower bound for the offline problem follows from this reduction
alone. The included reference replay uses exact rational arithmetic
and direct simple-cycle enumeration, and is not a performance or
Lean check. Run `python3 -B check.py | diff - REPLAY.log`.
