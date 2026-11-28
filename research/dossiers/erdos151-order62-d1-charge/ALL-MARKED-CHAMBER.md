# Shared discharge for isolated all-marked 14/14 senders

Assume the order-62 ambient graph, edge-minimal Ramsey core,
degree and clean-set hypotheses of [the one-D packet](README.md).
For a positive core-nine sender w, assume its 14 core-link
edges are precisely all edges in its ambient link, and the
three ambient neighbors outside its core neighborhood are
isolated in the ambient link. All twelve neighbors must be
marked. Use the twelve named order-62 charts as an input.

Every such w can send one unit using a common receiving
policy. Every receiver can accept its total load within
its negative score even when several different packets
apply to different senders. The three ghosts need not be
core-inactive. This does not exclude these senders or their
local hosts and does not prove Erdős Problem #151 at order 62.

## Exhaustion

The lower bound D≥19 follows from exhaustion of the 49
exterior vertices and the 104 incidence cap. The upper
bound D≤20 is the marked support cap. For D=21 all nine
olds would have D-degree three and the ghost sum would be
15. In the empty ghost graph, six doubles have only three
possible complementary singleton matches. With one ghost
edge ab, four distinct matched a/b singles would each need
their last D edge to a c-single, where c is the third ghost:
their same-label singles are forbidden by triangles,
opposite-label singles by a third common neighbor with
the opposite ghost, and a second complementary double by
K2,3. There is at most one c-single, which can take at
most two old edges. A two-edge ghost path fails the
common-neighbor equality. Thus D=21 is impossible.

* If any ghost has D-degree one, use the [one-D packet](README.md).
* If a ghost has D-degree zero, the remaining ghost pair can
  see at most eleven old cross incidences when nonadjacent
  (only two shared old neighbors), or at most nine when
  adjacent. Adding twice the internal edge count gives H≤11.
  The nine old degree caps give H≥2D−27, hence D=19 and
  H=11. The exact H=11 mask projection only uses old degrees
  and the total triple count; it places no constraint on the
  individual ghost degrees.
* Otherwise all three ghost D-degrees are at least two.
  For D=19 the range H=11–15 is exhausted by the
  [H11–13](D19-H11to13.md), [H14](D19-H14.md), and
  [H15](D19-H15.md) packets. For D=20 use
  [H13](D20-H13.md), [H14](D20-H14.md), and [H15](D20-H15.md).

The D19 packets were originally stated for inactive ghosts.
Their support equalities at ghosts count **ambient**
incidences, not core incidences. The ghost's adjacency to w
is lone because it is isolated in the ambient link. For any old
recipient e of w, a different sender w' adjacent to w in e's
receiving roster must be adjacent to e, and thus cannot be
one of w's ghosts. The marked-eight typing, core-nine
availability tests and all credited positions are at old owners.
No argument uses a ghost's core degree or the core status of
its exterior edges. The same packets therefore apply to active
ghosts without changing the finite models.

## One shared budget

Choose one applicable assignment per source. At a rank-eight
receiver, use the expanded kind-4 pair and kind-5 low-half
banks in the H15 supplement, and the existing mixed policy
for the other kinds. The earlier kind-4 independent high
position is covered because its paired low position is not
occupied. Earlier kind-5 half and fifth positions are
independent and fit in the independent half allowance.
All unchanged base units and half/quarter slots occupy the
same actual positions, not separate site budgets. A rank-eight
one-D receiver uses the existing kind-0 degree-four base unit;
rank-nine one-D receivers are separate and use their own
bound. The bound from the ambient roster is conservative
because its edge count dominates the core count there.

This is joint non-overload, not an assertion of strict surplus
in the combined policy. In particular, a strict gap proved
for a stand-alone one-D class or old kind-5 half slot need not
survive arbitrary mixing. The named nine-link atlas, the
existing exchange/stock geometry, the signed projections,
and the positive-RUP cases are inputs to this assembly;
the whole graph argument has not been verified in Lean.
