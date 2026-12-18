# Joint refresh-forest contingencies by virtual-tree compression

This is a defensive, metadata-only design check, not a key-recovery workflow
or a change to the KEM. It judges an entire proposed set of direct and
same-point difference observations jointly. It works on a fixed baseline
forest; a new difference across an unlisted edge is outside this theorem,
even if individually it would not form a cycle. It never takes real share,
refresh, or secret values.

**Theorem.** In the [refresh-forest model](PROOF.md), put \(d=k-1\), let \(T\)
be the number of epochs, \(R\) the number of baseline records, and \(h\) the
number of public evaluation sites. A baseline index can be built in
\(O(R+hd+Td^3)\) field/table operations and \(O(hd+Td^2)\) retained words.
For a batch of \(Q\) proposed records, let \(q\le2Q\) be the number of
distinct touched epochs, counting both endpoints of each proposed
difference. After indexing, joint privacy is decidable in
\[
 O\!\left(1+Q + q\log(q+1) + qd^3\log(T+1)\right)
\]
field/table operations, with query-local \(O(qd^2+Q+1)\) words and no
scan of untouched components. This uses indexed sites and expected
linear-time hashing to read and deduplicate records, or a deterministic
sorting cost in place of the hashing cost. The \(O(Q)\) term does not assume
reading a lot of duplicate input is free. The bound compares with rerunning
the static affine forest audit once per sparse batch (linear in \(T\)), not
with every sparse solver. For a single addition, the earlier gcd summary
remains preferable.

## The system being compressed

The following spaces encode only hypothetical *secret increments of 1*,
not marginals of the original secret-bearing observations. In the
homogeneous perturbation system for the full observation map, a
perturbation has a secret coordinate \(\lambda\) and epoch coordinates
\(z_v\in F^d\). The equations are
\[
 b_xz_v+\lambda=0 \quad\text{(direct)},\qquad
 b_x(z_w-z_v)=0 \quad\text{(difference)}.
\]
A vector with \(\lambda\ne0\) can be multiplied by \(\lambda^{-1}\), preserving
every equation and normalizing the secret coordinate to 1. Conversely, a
feasible vector for \(\lambda=1\) certifies all secret differences by scaling.
Conditional on a possible transcript, translating histories by these
perturbations gives a bijection between equally likely compatible histories
at any two secret values, proving statistical privacy in this model. If
there is no normalized solution, no two compatible histories have different
secrets. This applies to the augmented batch and to the baseline. A baseline
with no normalized solution is reported unsafe for every batch, including an
empty one; no added equation can restore feasibility. The identically zero
perturbation in the homogeneous system does not certify privacy.

For a private baseline, use the two-pass affine forest computation to store
each full vertex marginal \(M_v\) of the \(\lambda=1\) solutions. For a listed
edge \(uv\), store its ordered pair marginal
\[
 P_{uv}=\{(a,b)\in M_u\times M_v:\ b-a\in K_{uv}\}.
\]
The formula is exact: \(a\in M_u\) extends on the \(u\)-side of the removed
edge, and \(b\in M_v\) extends on the \(v\)-side. The two extensions are
disjoint, so the added edge condition is sufficient; necessity is immediate.
More generally, the entire baseline feasible set is the join of all these
pair marginals and the vertex marginals. Any assignment in the join obeys
every original direct constraint (included in the vertex marginals) and
edge difference constraint (included in the pair marginals), and any
baseline solution obeys all the marginals by definition.

An ordered pair factor lives on \(2d\) variables. For two consecutive
factors \(A(a,b),B(b,c)\), their composition is the projection of
\(A(a,b)\cap B(b,c)\) onto \((a,c)\). Eliminate over at most \(3d\) variables
to obtain a point and basis (or equivalent canonical affine equations),
in \(O(d^3)\) operations and \(O(d^2)\) words. Each factor is always stored
with \(O(d)\) equations. Associativity is simply the exchange of existential
quantifiers over the internal coordinates of a path.

## Static index and batch replay

Root each component and use a heavy-light decomposition, choosing a
largest child at each nonleaf. Each upward traversal across a light edge
at least doubles the subtree size. On each heavy chain, store all
relations from the chain head to a vertex on the chain, and store a
segment tree of composed relations along its edges. Both the number of
prefixes and the total number of segment-tree nodes are \(O(T)\).
An ancestor-to-descendant query traverses \(O(\log(T+1))\) light edges:
each supplies one bridging edge and one precomputed chain-head prefix.
Exactly one chain portion may instead be an arbitrary internal interval;
its relation needs \(O(\log(T+1))\) segment factors. All factors are combined
in the ordered (ancestor-to-descendant) direction. Preprocessing costs
\(O(Td^3)\) beyond the capped baseline records and site table. Heavy-light
chain heads also give \(O(\log(T+1))\) time for one lowest common ancestor.

Within each touched component, sort touched epochs by preorder and add the
LCAs of consecutive epochs. The resulting ancestor tree, with each vertex
joined to its nearest retained strict ancestor, has \(O(q)\) total
vertices. Indeed any internal branch point of the touched Steiner subtree
either is already touched or is an LCA of consecutive selected vertices
from two different child subtrees. Generate it with a stack over preorder,
using ancestor interval checks. Each compressed edge represents one path;
different compressed paths have disjoint internal vertices and overlap
only at retained endpoints. Use the precomputed ordered path relation as
its exact unqueried affine factor.

No proposed record is hidden inside a compressed path. A direct mark
touches and retains its epoch. A difference mark on a listed edge retains
both adjacent endpoints, so this original edge appears without compression
as an edge of the virtual tree. Intersect its relation with all proposed
difference equations; intersect each vertex condition with all proposed
direct equations there. Optional Vandermonde caps are sound: \(d\)
distinct supplemental difference points already set the corresponding
difference polynomial to zero, while \(d+1\) distinct direct points
already make the normalized system inconsistent.

Why is the virtual system exact? Every original feasible augmented
assignment restricts to a feasible compressed one. Conversely, each
satisfied compressed relation can be extended along its path; the
extensions agree at endpoints and have disjoint internal vertices.
Any original edge off the resulting subtree belongs to a branch attached
at only one vertex. The chosen value at that attachment is in its
baseline full marginal and can be extended into the branch by taking a
witness original baseline solution for that value. Such branch extensions
are independently compatible and have no proposed observations. When a
component has only one retained epoch its full marginal suffices; an
untouched component remains at its already feasible baseline and requires
no query work.

Check the virtual tree bottom up. To send a message from \(v\) to its
virtual parent \(u\), intersect the pair relation with the accumulated
child-compatible affine space at \(v\), project onto \(u\), then
intersect with the accumulated space at \(u\). Canonicalize after every
intersection, including at high-degree vertices. Each edge takes
\(O(d^3)\) operations after its path and local equations are built. Summing
the \(O(q)\) path queries, LCA calls, and small projections gives the
stated bound. The earlier single-mark gcd cannot replace a pair factor
because it forgets dependencies between individually safe marks.

## Replay

Run <code>python replay_batch.py</code> beside <code>verify.py</code> from
the baseline audit. The comparison assembles every original
epoch-coefficient row independently and compares coefficient and augmented
ranks using its own dense literal elimination. The large path, star, and
binary-tree fixtures have a known answer from their all-slopes-frozen
edges. A two-epoch \(k=2\), GF(7) example explicitly shows the failure of
auditing a batch pointwise: one baseline difference observes slope
equality, and two proposed direct marks at distinct nonzero points are
individually compatible but jointly inconsistent.

The replay checked 945 baseline profiles (582 feasible), 8,505 complete
supplemental batches (3,312 feasible), and 840 additional checks on
1,536-epoch path, star, and binary-tree fixtures.

The theorem is over a finite field, while the controls use small prime
fields and generated public site metadata. It does not claim deployment,
actual secure erasure, protection against quantum-query models or
unmodeled side channels, or Lean verification.
