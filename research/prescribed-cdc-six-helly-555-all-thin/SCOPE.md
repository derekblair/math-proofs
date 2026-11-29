# Combined six-mark geometric reduction

Conditional on the certified ordinary and unconstrained-relative five-mark
results and the finite six-mark case packages enumerated below.

If two label Steiner subtrees in a trivalent tree are disjoint, an edge
between them separates a nonempty exclusive mark set on each side; at most
four marks can occupy both sides. The proper-cut cases for overlaps at
most two, exactly three, and exactly four rule out such a cut in a robust
no-flow object. The latter includes the thin endpoint and vertical
terminal pair packets. By the Helly property for subtrees of a tree the
six Steiner subtrees thus have nonempty common intersection I.

At a vertex v of I each mark appears in at least two incident arms, so
the three support sizes sum to at least 12. An incident edge is in I iff
its away arm has full support: each mark necessarily occurs on the v-side
because it occurs in at least two arms, and being present on the other
side is exactly what puts that edge in the mark's Steiner subtree. Thus
if I were just a vertex every arm would have size at most 5. Sorting and
using the sum constraint leaves exactly the following seven possibilities.

- (2,5,5): both-horizontal theorem, the no-horizontal terminal scan, and
  the one-horizontal backwards scan.
- (3,4,5) and (4,4,5): the one-five Helly closure packet.
- (3,5,5): one-horizontal backwards and no-horizontal indexed scans,
  supplemented by the both-vertical terminal check and the two-horizontal
  theorem.
- (4,4,4): balanced Helly four-support case packet.
- (4,5,5): complete 455 packet and the two-horizontal theorem.
- (5,5,5): two-horizontal theorem, two-rich (vertical/vertical or
  horizontal/vertical plus thin) packet, exactly-one-rich packet, and
  this all-thin terminal scan.

Together these rule out I being a singleton. Consequently any remaining
robust six-mark no-flow tree must have an edge of I with every mark
occurring on both sides of that edge. This is a necessary condition only;
the nontrivial-core case, the six-mark theorem, and the full prescribed
cycle-double-cover problem remain open. The finite case packages combine
exact reproducible C++ calculations and separately verified ordinary
Lean identities, not an end-to-end Lean theorem for this combination.

The exact companion artifact versions are pinned in CASE-DEPENDENCIES.sha256.
