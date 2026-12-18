# Joint contingencies across sparse new observation pairs

This extends the [metadata-only virtual-tree audit](JOINT-FOREST-BATCH.md).
The baseline remains a forest, but a proposed batch can now contain
difference marks between **arbitrary** distinct epochs, including across
components and around cycles. No share, difference value, key or user
record is supplied. The public inputs are only epoch pairs and public
site indices; the computation remains the normalized secret-increment
feasibility audit, with the same statistical and deployment limits.

Let \(T,d\) and the index be as before. A batch has \(Q\) marks, \(q\)
distinct touched epochs, and \(r\) distinct unordered **off-forest** pairs
receiving one or more proposed difference marks. The batch is decidable
in
\[
 O\!\left(1+Q+q\log(q+1)+ qd^3\log(T+1) + (rd)^3\right)
\]
field/table operations, with \(O(1+Q+qd^2+(rd)^2)\) query-local words, using
the same indexed sites and batching conventions. This compares to dense
literal rank on \(Td\) variables or rerunning a static forest pass plus
global elimination; it is not a comparison to every general sparse
solver. Many proposed observations on original vertices or links need
not make the remaining dense system large. Large numbers of distinct
new pairs can make the cubic last term expensive.

First build the previously proved virtual forest for **all** touched
epochs, including both endpoints of every new pair. Insert all proposed
direct marks and listed-link difference marks. Defer just the difference
marks on new pairs, writing \(W\) for their endpoint set, so \(|W|\le2r\).
The first forest is exact jointly on its retained variables independently
of future equations on \(W\): it is the projection of the original baseline
plus the already inserted marks. Thus adding arbitrary relations valued
only in \(W\) after this projection preserves equivalence.

Keep every vertex of \(W\). Eliminate any other virtual vertex of current
degree 0, 1, or 2:

* At degree zero, just check the affine local space is nonempty.
* At degree one, restrict the incident relation by the removed vertex's
  local space, project onto the neighbor, and intersect the result with the
  neighbor's local space.
* At degree two, intersect both ordered edge factors and the local space
  on the middle variable, then project onto the ordered pair of remaining
  endpoints. Replace both old edges by this exact affine relation.

Any empty projected space certifies infeasibility. These substitutions
are existential eliminations, not only necessary conditions. They preserve
the exact projection on every unremoved vertex. They cost \(O(d^3)\) each
using at most \(3d\) variables and a constant number of canonical factors.
The intermediate structure remains a forest, since suppressing a
degree-two vertex cannot make a cycle. An elimination queue costs \(O(q)\)
additional operations: each deletion touches at most two neighbors, and
suppression preserves both their degrees.

At termination every non-endpoint survivor has degree at least 3. For
a remaining tree with edges, \(\sum_v(\deg(v)-2)=-2\) implies the number
of its degree-at-least-three vertices is at most its number of leaves
minus two. Every leaf is in \(W\). A surviving isolated vertex belongs to
\(W\) as well. Thus there are at most \(2|W|\le4r\) surviving vertices
even if the virtual forest was originally much larger. An affected
component with no \(W\) vertices disappears completely unless found
infeasible. A previously untouched component is still decided by the
baseline.

There are \(O(rd)\) canonical local and forest-link rows on the surviving
vertices. Each off-forest pair contributes at most \(d\) independent
rows, since \(d\) distinct nonzero evaluations force the entire difference
polynomial to vanish by Vandermonde independence; retain all if there are
fewer. Add those rows and check exact rank with \(O(rd)\) variables. This
accounts for arbitrary dependencies among the proposed edges, including
cycles and connections across original components. If \(r=0\), the
small-core step is vacuous.

## Exact controls

Run <code>python replay_chords.py</code> beside <code>verify.py</code> and
the first virtual-tree companion. It compares the result to independent
dense coefficient and augmented rank on **all** original epochs. The
replay checked 693 baseline profiles and 8,316 exact batches, of which
6,513 included an off-forest pair and 4,820 were jointly feasible. The
four large fixtures give explicit feasible and infeasible cases with 2,048
touched epochs and at most two surviving core epochs. These controls
exercise a new link within a baseline component, a link traversing an
unobserved baseline boundary with independent states, and one joining
distinct original components. No candidate scheme is deployed; no real
observations, Lean result, or protection outside the model is claimed.
