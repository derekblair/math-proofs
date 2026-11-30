# Uniform triangle-density via incompatible facial families

Let G be a finite connected simple cubic graph polyhedrally
cellularly embedded in a closed connected surface of Euler
characteristic χ. In the first quotient contracting its
facial triangles, let T count its facial triangles, and b
count its unmarked vertices on none of those triangles.
If G has none of the simple cycle lengths 4, 8, 16, 32,
then
\[
 T\le\frac{311}{185}b-\frac{144}{17}\chi,\qquad
 |V(G_2)|\le\frac{16407}{4448}b-\frac{31495}{3336}\chi ,
\]
where \(G_2\) is the second quotient. These bounds impose
no restriction on the degrees, edge-width, or either count.
For example, a projective-plane map with
\(T>(311/185)b-144/17\) has one of the four short powers.
In terms of u, the number of original vertices outside
facial triangles, \(u=T+b\), and the triangle obstruction
reads \(496T>311u-(26640/17)\chi\).
This is not an unrestricted solution.

## Incompatible facial families

Use the [cap-free homogeneous model](BASE.md): finite
face states through degree 12, exact bare-star restrictions
through degree 8, the total incidences of all face degrees
≥13 in one tail, and the Hall cuts for subsets of clean
short faces. Vertex types are U (bare), M (first mark)
and S (second mark), with each S having exactly one long
corner among its three. A facial state is \((d,u,m,s,k)\).
The [two-contraction proof](CONTRACTION.md) establishes the
simple cubic polyhedral second quotient and the interval
\([d+m+2s+k,d+2m+6s]\) of original lengths lifted by a simple
second-core cycle, where k counts its long traversals.

Here extend the face-pair test to **all endpoint colours**:
if two faces share an edge then its endpoints have some
counts \(u_e,m_e,s_e\) summing to two, bounded by their
respective palettes. On its \(s_e\) endpoints of type S,
let a and c count the long flags of the two old faces.
Thus \(a+c\le s_e\), and both flag counts must extend to
their stated k totals away from the shared endpoints.
For actual adjacency the union is a disk with a simple
boundary containing all vertices of its faces (they share
just that edge), of degree \(d_1+d_2-2\). Its U/M/S totals
are the sums minus the shared endpoint counts, and its long
total is \(k_1+k_2+s_e-2(a+c)\): at a shared S the third
corner is long iff both old corners are short.
If no endpoint/flag option avoids all targets on this
boundary, then the two states cannot meet. This is a
necessary compatibility test, not an assumption that any
accepted option is realizable.

Consider states of degree at most eight that cannot meet
themselves (two distinct faces of that same state). Form
a finite simple graph on these states, linking states that
cannot meet one another. Use any clique of that graph
as a facial family; the implementation generates maximal
cliques by deterministic recursion. All faces belonging
to a family are pairwise vertex-disjoint, since in a
cubic polyhedral map faces meeting at a vertex share an
edge. Each family A thus gives two inequalities:

1. Its vertex demand \(\sum_{f\in A}d_fx_f\) is at most
   \(|V(G_2)|\), supplied in the homogeneous matrix by
   one third of the total face degrees.
2. Its edge-contact demand (the same sum) must be met
   by outside states compatible with at least one member
   and the unrestricted tail. Each finite outside face
   contributes at most \(\lfloor d/2\rfloor\) slots, since
   contacts with the disjoint family use disjoint endpoints.
   Unlike a clean family, these contacts may use U. Tail
   capacity is bounded by half its total degree.

These strengthen the prior cuts and require no additional
map census. Checking maximality is not needed for the
inequality's soundness; every used clique's pair constraints
are explicitly computed.

## Certificate replay

The two objectives are negatives of total S incidence and
total degree, respectively (equal to \(-3T\) and
\(-3|V(G_2)|\)). Each supplied rational combination uses
nonpositive multipliers for inequality rows written
left≤right, and arbitrary equality multipliers. Its weighted
coefficient in each nonnegative variable is at most the
objective coefficient. The right-hand sides are those of
the homogeneous model: \(3b\) for bare incidence, \(b\) for
star count, \(6\chi\) for Euler, and zero otherwise.
This proves precisely the two displayed inequalities.
The generator leaves Euler's \(6\chi\) on the left as a
column, but the verifier checks all face, star, and tail
columns and retains this Euler parameter on the right
when deriving the result, valid for any χ.

Replay with \`python3 verify.py\`; it uses only Python
and exact rational arithmetic, no numerical solver.
Topology is written rather than Lean-formalized.
